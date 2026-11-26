## Odd Zeta Four v1.0.0

This release contains the G46 Lean 4 formalization of the theorem that at least one of $\zeta(7), \zeta(9), \zeta(11), \zeta(13)$ is irrational.

The construction combines a staircase kernel with a nonvanishing argument at primes of the form $39n+1$, a five-band arithmetic bound, and a bent-contour estimate using Jensen circle measures. The frozen certifier gives
$A\le -6.110891966$ and $C\le 6.048509190806$, with a net exponent bounded above by $-0.062382775194$. The asymptotic estimates used in the Lean assembly give $A+C\le -0.060$.

The public Lean entry point is `OddZetaFour.G46.exists_irrational_riemannZeta_seven_to_thirteen`. It has precisely the three standard axiom dependencies `propext`, `Classical.choice`, and `Quot.sound`. The repository includes the exact-signature and axiom audit, 243 kernel-checked certificate targets, the frozen numerical certificate, the standard-library Python verifier, and the generators for the 280 Lean data files.

The source snapshot also includes the English paper as LaTeX and PDF. See the repository README for the pinned toolchain and reproduction steps. The baseline is the five-value B40a formalization. [B40a v1.1.0 archive](https://doi.org/10.5281/zenodo.24530997) · [B40a concept DOI](https://doi.org/10.5281/zenodo.24528774)
