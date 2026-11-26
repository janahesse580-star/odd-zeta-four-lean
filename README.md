# Odd Zeta Four

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24554179.svg)](https://doi.org/10.5281/zenodo.24554179)

**G46 Lean 4 formalization, version 1.0.0**

At least one of $\zeta(7),\zeta(9),\zeta(11),\zeta(13)$ is irrational. The public
Lean theorem is
`OddZetaFour.G46.exists_irrational_riemannZeta_seven_to_thirteen` and uses
Mathlib's `riemannZeta` and `Irrational` definitions.
[Public entry point](OddZetaFour.lean) · [Main theorem](OddZetaFour/G46/Final.lean)

The determinant method and part of the verification infrastructure build on the
B40a five-value formalization. G46 uses a staircase kernel and a seven-zone
prime argument to obtain the four-value conclusion.
[B40a v1.1.0](https://doi.org/10.5281/zenodo.24530997) · [B40a concept DOI](https://doi.org/10.5281/zenodo.24528774)

## Paper and proof

[Paper PDF](paper/odd_zeta_four_g46.pdf) · [LaTeX source](paper/odd_zeta_four_g46.tex)

| Ingredient | Frozen G46 choice |
| --- | --- |
| Kernel | `G46-s10-g8-base` with $L=46$, $U=18$ and $s=10$ |
| Determinant and scale | Rank $70n$ and normalizer $3220n^2$ |
| Denominator offsets | $(0,0,0,0,2,3,4,5,6,7)$ |
| Left zero intervals | $((0,10),(-1,10),(-2,10),(-3,11),(-4,12))$ with reflected partners |
| Prime nonvanishing | $p=39n+1$ and seven positive-rank zones with $70n$ selected jets |
| Analytic geometry | 18 knots, 74 conjugate circle pairs, 189 endpoints and 188 curvature panels |
| Certified budgets | $A\le -6.110891966$ and $C\le 6.048509190806$ |
| Net certified budget | $A+C\le -0.062382775194$ |

The four-coordinate evaluation identity, prime gate, arithmetic rate and
analytic rate enter the final assembly. The Lean assembly uses the rational
rates $-6110/1000$ and $6050/1000$. Its net rate is $-0.060$.

| Proof component | Source |
| --- | --- |
| Kernel and evaluation identity | [Model](OddZetaFour/G46/Model.lean) · [Identity](OddZetaFour/G46/Identity/) |
| Unconditional prime gate | [Stage 2C](OddZetaFour/G46/Stage2C.lean) · [Local blocks](OddZetaFour/G46/Padic/) |
| Arithmetic bridge | [Arithmetic](OddZetaFour/G46/Arithmetic/) · [Assembly](OddZetaFour/G46/Stage3A3Results.lean) |
| Contour, potential and analytic rate | [Analysis](OddZetaFour/G46/Analysis/) · [Analytic rate](OddZetaFour/G46/Analysis/AnalyticRate.lean) |
| Finite certificates | [Lean checks](OddZetaFour/G46/Certificate/) · [Frozen values](g46/certificate.json) |

## Reproduce the verification

Use Git, Elan and Python 3.11 or later. The pinned compiler is
Lean 4.34.0-rc2 and the Mathlib revision is
`dc4b8d60d5edb3c493c3662126b1b7ccae7d67cf`.
Run these commands from the checkout root in a shell that writes UTF-8 output.

```sh
lake exe cache get
lake build
lake env lean -j1 OddZetaFourAudit.lean > audit.txt
python -I -S scripts/check-release.py audit audit.txt
python -I -S verify-certificate-g46.py
python -I -S scripts/check-release.py regenerate
```

On Linux, `bash scripts/lake-bounded.sh build` runs the same Lake build with
at most two concurrent Lean processes. CI uses `ubuntu-24.04` and runs four
checks for the build, the signature and axiom audit, independent Python
verification, and fresh regeneration of exactly 280 Lean files.
[Workflow](.github/workflows/ci.yml) · [Build wrapper](scripts/lake-bounded.sh)

The generator writes the original line endings explicitly. The 32 generated
regression fixtures in `g46/pilots/` are part of the 280-file comparison.
[Generation entry point](g46/generate.py)

The main declaration has the following Lean type and axiom set.

```lean
∃ s ∈ ({7, 9, 11, 13} : Finset ℕ), Irrational ((riemannZeta (s : ℂ)).re)
```

```text
[propext, Classical.choice, Quot.sound]
```

The release audit checks 960 declarations. It verifies the exact type in Lean
and the exact three-axiom set for the main theorem and six supporting
declarations. The other declarations may use subsets of the same set.
The 243 frozen certificate targets are checked by the
Lean kernel. The Python verifier separately recomputes the finite arithmetic
and analytic bounds using the standard library.
[Audit entry point](OddZetaFourAudit.lean) · [Independent verifier](verify-certificate-g46.py)

The local PNT dependency vendors the selected modules, pinned source
revisions, and Lean compatibility transformation. The vendored file hashes
and upstream license notices accompany the sources.
[PNT provenance](PNTDependency/provenance.json) · [Dependency licenses](PNTDependency/licenses/)

## Recorded verification and citation

The shipped build and audit logs record the Windows verification of the release
directory with cached pinned dependencies and previously checked proof objects.
The workflow defines a separate build on the GitHub-hosted Linux runner.

- [Lake build](reports/lake-build.log)
- [Lean signature and axioms](reports/axioms.log)
- [Release policy](reports/audit-policy.log)
- [Independent certificate](reports/python-certificate.log)
- [Byte-for-byte regeneration](reports/generated-diff.log)
- [Dependency and proof-source integrity](reports/dependencies.log)

Version 1.0.0 is authored by **JanaHesse580** (<JanaHesse580@gmail.com>).
The software license is MIT. Compile the paper with two runs of pdfLaTeX
from the paper directory, or with `latexmk -pdf odd_zeta_four_g46.tex`.
[Citation metadata](CITATION.cff) · [License](LICENSE)

JanaHesse580. (2026). *Odd Zeta Four: The G46 Lean 4 formalization*
(Version 1.0.0) [Software]. Zenodo.
[Version DOI `10.5281/zenodo.24554180`](https://doi.org/10.5281/zenodo.24554180) ·
[Concept DOI `10.5281/zenodo.24554179`](https://doi.org/10.5281/zenodo.24554179)

[Release notes](Release-v1.0.0.md) · [Windows preflight](scripts/push-github.ps1)
