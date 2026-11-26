# Requires Git 2.28 or later. GitHub CLI is required only for -Push.
[CmdletBinding(SupportsShouldProcess)]
param(
    [string]$Root = (Split-Path -Parent $PSScriptRoot),
    [string]$ArchivePath,
    [switch]$Push,
    [ValidatePattern('^[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?$')]
    [string]$Owner
)

$ErrorActionPreference = 'Stop'
$OutputEncoding = [Text.UTF8Encoding]::new($false)
$repoName = 'odd-zeta-four-lean'
$sizeLimit = 50MB
$reports = @(
    'reports/lake-build.log', 'reports/axioms.log', 'reports/audit-policy.log',
    'reports/python-certificate.log', 'reports/regeneration.log',
    'reports/cache-integrity.log', 'reports/reproduction.log', 'reports/preflight.log',
    'reports/generated-diff.log', 'reports/dependencies.log'
)
$required = @(
    '.gitattributes', '.gitignore', '.github/workflows/ci.yml', 'LICENSE',
    'README.md', 'CITATION.cff', 'OddZetaFour.lean', 'OddZetaFourAudit.lean',
    'lean-toolchain', 'lakefile.toml', 'lake-manifest.json',
    'g46/certificate.json', 'g46/generate.py', 'verify-certificate-g46.py',
    'scripts/check-release.py', 'scripts/push-github.ps1',
    'paper/odd_zeta_four_g46.tex', 'paper/odd_zeta_four_g46.pdf'
) + $reports[0..3]
$rootFiles = @(
    '.gitattributes', '.gitignore', '.zenodo.json', 'LICENSE', 'README.md',
    'CITATION.cff', 'OddZetaFour.lean', 'OddZetaFourAudit.lean', 'lean-toolchain',
    'lakefile.toml', 'lake-manifest.json', 'verify-certificate-g46.py',
    'Release-v1.0.0.md'
)

function Invoke-Checked {
    param([string]$Program, [string[]]$Arguments)
    # Windows PowerShell can wrap native progress on stderr as an error record.
    $ErrorActionPreference = 'Continue'
    & $Program @Arguments
    if ($LASTEXITCODE -ne 0) {
        throw "$Program exited with code $LASTEXITCODE."
    }
}

function Invoke-Probe {
    param([string]$Program, [string[]]$Arguments)
    $ErrorActionPreference = 'Continue'
    $value = & $Program @Arguments 2>$null
    [pscustomobject]@{ Code = $LASTEXITCODE; Value = $value }
}

function Assert-ReleasePath([string]$Path) {
    if ($Path -match '[\\:\x00-\x1f]' -or $Path -match '(?:^|/)\.{1,2}(?:/|$)' -or
        $Path -match '(?:^/|//)' -or
        $Path -match '(?:^|/)(?:\.git|\.lake|build|ci-logs|__pycache__|\.pytest_cache|node_modules)(?:/|$)') {
        throw "Forbidden release path: $Path"
    }
}

function Assert-ReleaseFile([string]$Path, [long]$Length) {
    Assert-ReleasePath $Path
    if ($Path -cnotin $rootFiles -and
        $Path -cnotmatch '^(?:\.github|OddZetaFour|OddZetaSix|PNTDependency|g46|paper|reports|scripts)/') {
        throw "Unexpected release file: $Path"
    }
    if (($Path -cmatch '^reports/' -and $Path -cnotin $reports) -or
        ($Path -notin $reports -and $Path -match '\.log$') -or
        $Path -match '(?:\.olean(?:\..*)?|\.ilean|\.py[co]|\.aux|\.out|\.toc|\.synctex(?:\.gz)?|\.fls|\.fdb_latexmk|\.bbl|\.blg|\.bcf|\.run\.xml|\.xdv|\.dvi|\.lof|\.lot|\.nav|\.snm|\.vrb|\.tmp|\.bak|\.zip|~)$' -or
        $Path -match '(?:^|/)audit\.txt$') {
        throw "Unexpected log, archive, or temporary file: $Path"
    }
    if ($Length -ge $sizeLimit) {
        throw "File is at or above the 50 MiB limit: $Path"
    }
}

function Assert-Index([string[]]$GitContext, [string[]]$Paths) {
    $entries = @(Invoke-Checked git ($GitContext + @('ls-files', '--stage')))
    if ($entries.Count -ne $Paths.Count) {
        throw 'Git would stage a different file set. Inspect the repository ignore rules.'
    }
    $tab = [char]9
    $indexed = [System.Collections.Generic.Dictionary[string,string]]::new([StringComparer]::Ordinal)
    foreach ($entry in $entries) {
        if ($entry -notmatch "^100(?:644|755) ([0-9a-f]{40}|[0-9a-f]{64}) 0${tab}(.+)$") {
            throw "Unexpected Git index entry: $entry"
        }
        $indexed.Add($Matches[2], $Matches[1])
    }
    # Compare Git blobs against the actual files, including their line endings.
    $rawIds = @($Paths | & git @GitContext hash-object --no-filters --stdin-paths)
    if ($LASTEXITCODE -ne 0 -or $rawIds.Count -ne $Paths.Count) {
        throw 'Could not hash every release file through Git.'
    }
    for ($i = 0; $i -lt $Paths.Count; $i++) {
        if ($indexed[$Paths[$i]] -cne $rawIds[$i]) {
            throw "Git would change or omit the exact bytes of $($Paths[$i]). Review .gitattributes and .gitignore."
        }
    }
}

$rootItem = Get-Item -LiteralPath $Root
if (-not $rootItem.PSIsContainer -or ($rootItem.Attributes -band [IO.FileAttributes]::ReparsePoint)) {
    throw 'Select a regular release directory.'
}
$rootPath = $rootItem.FullName
$rootPrefix = $rootPath.TrimEnd([char]92, [char]47) + [IO.Path]::DirectorySeparatorChar
$files = [System.Collections.Generic.Dictionary[string,IO.FileInfo]]::new([StringComparer]::Ordinal)
$directories = [System.Collections.Generic.Stack[IO.DirectoryInfo]]::new()
$directories.Push($rootItem)
while ($directories.Count) {
    foreach ($item in Get-ChildItem -LiteralPath $directories.Pop().FullName -Force) {
        $path = $item.FullName.Substring($rootPrefix.Length).Replace([char]92, [char]47)
        if ($path -ceq '.git') { continue }
        Assert-ReleasePath $path
        if ($item.Attributes -band [IO.FileAttributes]::ReparsePoint) {
            throw "Reparse points are excluded from the release: $path"
        }
        if ($item.PSIsContainer) {
            $directories.Push($item)
        } else {
            Assert-ReleaseFile $path $item.Length
            $files.Add($path, $item)
        }
    }
}
foreach ($path in $required) {
    if (-not $files.ContainsKey($path)) {
        throw "Missing required release file at the expected path: $path"
    }
}
$paths = @($files.Keys | Sort-Object)

if ($ArchivePath) {
    Add-Type -AssemblyName System.IO.Compression.FileSystem
    $archiveFile = (Get-Item -LiteralPath $ArchivePath).FullName
    $zip = [IO.Compression.ZipFile]::OpenRead($archiveFile)
    $sha = [Security.Cryptography.SHA256]::Create()
    $seen = [System.Collections.Generic.HashSet[string]]::new([StringComparer]::OrdinalIgnoreCase)
    $zipCount = 0
    try {
        foreach ($entry in $zip.Entries) {
            $entryPath = $entry.FullName.TrimEnd([char]47)
            Assert-ReleasePath $entryPath
            if (-not $seen.Add($entryPath)) { throw "Duplicate ZIP path: $entryPath" }
            if ($entry.FullName.EndsWith('/')) { continue }
            $zipCount++
            Assert-ReleaseFile $entryPath $entry.Length
            if (-not $files.ContainsKey($entryPath) -or $files[$entryPath].Length -ne $entry.Length) {
                throw "ZIP layout or file size differs from the release root: $entryPath"
            }
            $stream = $entry.Open()
            try { $a = [BitConverter]::ToString($sha.ComputeHash($stream)) } finally { $stream.Dispose() }
            $stream = $files[$entryPath].OpenRead()
            try { $b = [BitConverter]::ToString($sha.ComputeHash($stream)) } finally { $stream.Dispose() }
            if ($a -cne $b) { throw "ZIP bytes differ from the release root: $entryPath" }
        }
    } finally {
        $zip.Dispose()
        $sha.Dispose()
    }
    if ($zipCount -ne $files.Count) { throw 'The ZIP omits files from the release root.' }
    Write-Host "PASS root-level ZIP layout and SHA-256 for all $zipCount files."
}

$git = @('-C', $rootPath, '-c', 'core.autocrlf=false', '-c', 'core.safecrlf=false', '-c', 'core.quotePath=false')
$gitRootProbe = Invoke-Probe git ($git + @('rev-parse', '--show-toplevel'))
$gitRoot = $gitRootProbe.Value
$ownGit = $gitRootProbe.Code -eq 0 -and [IO.Path]::GetFullPath($gitRoot) -eq $rootPath
if ($ownGit) {
    & git @git rev-parse --verify --quiet HEAD | Out-Null
    $hasCommit = $LASTEXITCODE -eq 0
    if ($hasCommit -and @(Invoke-Checked git ($git + @('status', '--porcelain=v1', '--untracked-files=all'))).Count) {
        throw 'The release checkout has uncommitted changes. Use a clean checkout or a fresh extraction.'
    }
} elseif (Test-Path -LiteralPath (Join-Path $rootPath '.git')) {
    throw 'The release directory contains invalid Git metadata.'
}

# Stage in disposable Git metadata so preflight leaves the release worktree and its index alone.
$tempRoot = (Get-Item -LiteralPath ([IO.Path]::GetTempPath())).FullName
$tempPath = Join-Path $tempRoot ("g46-preflight-" + [Guid]::NewGuid().ToString('N'))
if ($tempPath.StartsWith($rootPrefix, [StringComparison]::OrdinalIgnoreCase)) {
    throw 'The temporary directory must be outside the release tree.'
}
try {
    Invoke-Checked git @('init', '--bare', '--quiet', '--initial-branch=main', $tempPath)
    $probe = $git + @('--git-dir', $tempPath, '--work-tree', $rootPath)
    $ignoredProbes = @(
        '.lake/packages/probe', 'build/probe', 'ci-logs/probe', 'audit.txt',
        'paper/probe.aux', 'paper/probe.log', 'paper/probe.out', 'probe.olean',
        '__pycache__/probe.pyc'
    )
    $ignored = @(& git @probe check-ignore --no-index -- @ignoredProbes)
    if ($LASTEXITCODE -ne 0 -or $ignored.Count -ne $ignoredProbes.Count) {
        throw 'Required cache, build, audit, or LaTeX paths are missing from .gitignore.'
    }
    Invoke-Checked git ($probe + @('add', '--all', '--', '.'))
    Assert-Index $probe $paths
} finally {
    if (Test-Path -LiteralPath $tempPath) {
        $resolved = Get-Item -LiteralPath $tempPath
        if ($resolved.FullName -ne $tempPath -or
            $resolved.Parent.FullName.TrimEnd([char]92, [char]47) -ne $tempRoot.TrimEnd([char]92, [char]47) -or
            $resolved.Name -notmatch '^g46-preflight-[0-9a-f]{32}$' -or
            ($resolved.Attributes -band [IO.FileAttributes]::ReparsePoint)) {
            throw "Refusing to remove unexpected temporary path: $tempPath"
        }
        Remove-Item -LiteralPath $resolved.FullName -Recurse -Force -WhatIf:$false -Confirm:$false
    }
}
Write-Host "PASS root and exact prospective Git index for $($files.Count) files. Per-file limit: 50 MiB."
if (-not $Push) { return }

if (-not $Owner) { throw 'Pass an explicit -Owner for -Push.' }
if ($gitRoot -and -not $ownGit) { throw 'Extract the release outside its enclosing Git repository before pushing.' }
$repo = "$Owner/$repoName"
$remoteUrl = "https://github.com/$repo.git"
if (-not $PSCmdlet.ShouldProcess($repo, 'Create or use the public repository and push its initial main commit')) { return }
Invoke-Checked gh @('auth', 'status', '--hostname', 'github.com')
if (-not $ownGit) { Invoke-Checked git ($git + @('init', '--initial-branch=main')) }
if ((Invoke-Checked git ($git + @('branch', '--show-current'))) -cne 'main') {
    throw 'The initial release must be on branch main.'
}
$remotes = @(Invoke-Checked git ($git + @('remote')))
if ($remotes.Count -and ($remotes.Count -ne 1 -or $remotes[0] -cne 'origin' -or
    (Invoke-Checked git ($git + @('remote', 'get-url', 'origin'))) -ne $remoteUrl -or
    (Invoke-Checked git ($git + @('remote', 'get-url', '--push', 'origin'))) -ne $remoteUrl)) {
    throw "Expected an empty remote list or origin set to $remoteUrl."
}
if ($hasCommit -and (Invoke-Checked git ($git + @('rev-list', '--count', 'main'))) -ne '1') {
    throw 'Use a fresh extraction or retry from its single initial commit.'
}
Invoke-Checked git ($git + @('add', '--all', '--', '.'))
Assert-Index $git $paths
if (-not $hasCommit) {
    Invoke-Checked git ($git + @('commit', '-m', 'Release G46 formalization v1.0.0'))
}
if (@(Invoke-Checked git ($git + @('status', '--porcelain=v1', '--untracked-files=all'))).Count) {
    throw 'The release changed during staging or commit.'
}
$sha = Invoke-Checked git ($git + @('rev-parse', 'HEAD'))
$repoProbe = Invoke-Probe gh @('repo', 'view', "github.com/$repo", '--json', 'visibility', '--jq', '.visibility')
$visibility = $repoProbe.Value
if ($repoProbe.Code -ne 0) {
    Invoke-Checked gh @('repo', 'create', $repo, '--public')
    $visibility = Invoke-Checked gh @('repo', 'view', "github.com/$repo", '--json', 'visibility', '--jq', '.visibility')
}
if ($visibility -cne 'PUBLIC') { throw "Expected a public repository: $repo" }
$heads = @(Invoke-Checked git ($git + @('ls-remote', '--heads', $remoteUrl)))
if ($heads.Count -and ($heads.Count -ne 1 -or $heads[0] -cne "$sha$([char]9)refs/heads/main")) {
    throw 'The remote has branch history different from this initial release.'
}
if (-not $remotes.Count) { Invoke-Checked git ($git + @('remote', 'add', 'origin', $remoteUrl)) }
Invoke-Checked git ($git + @(
    '-c', 'credential.helper=', '-c', 'credential.helper=!gh auth git-credential',
    'push', '--set-upstream', 'origin', 'main'
))
Write-Host "Pushed $sha to https://github.com/$repo"
