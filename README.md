# Galerkin limits of slow manifolds through a reaction–diffusion fold

[![Lean verification](https://github.com/h-lu/pde-slow-manifold-double-limit-public/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/pde-slow-manifold-double-limit-public/actions/runs/52201330556)

**Formalization scope:** Theorems A, B, C, 8.3 and 10.6: all five selected results passed official verification. [official run](https://github.com/h-lu/pde-slow-manifold-double-limit-public/actions/runs/52201330556).

**Haibo Lu · Shanghai Institute of Technology · December 2026**

[![Paper](https://img.shields.io/badge/Paper-PDF-blue)](paper/fold.pdf) [![License: CC BY 4.0](https://img.shields.io/badge/License-CC%20BY%204.0-lightgrey.svg)](LICENSE-PAPER.md)  [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25656614.svg)](https://doi.org/10.5281/zenodo.25656614)

[Zenodo preprint and reproduction archive](https://doi.org/10.5281/zenodo.25656614) · [Hexagon 2612.08376v1](https://hexagonmath.org/2612.08376v1).

## The problem and why it matters

Geometric singular perturbation theory explains how low-dimensional slow manifolds continue across nonhyperbolic folds. For fast–slow reaction–diffusion PDEs, the Galerkin truncation introduces a second singular limit: the number of spatial modes tends to infinity while the fast–slow parameter tends to zero. Engel, Hummel, Kuehn, Popović, Ptashnyk and Zacharis, [*Nonlinearity* 37 (2024), 115017](https://doi.org/10.1088/1361-6544/ad7fc2), ask in §6 whether a limiting invariant slow manifold survives beyond a fold, and what happens to this double limit. A geometrically accurate approximation requires more than accurate individual trajectories or point sets; it must also control tangent spaces, which carry the linearized dynamics.

## Main results

- **Theorem A — genuinely infinite-dimensional continuation.** For a specified class of smooth fast–slow Neumann systems on a fixed interval and a chosen family of natural entrance charts, construct an infinite-dimensional locally forward invariant C¹ slow manifold through a reaction–diffusion fold. At each fixed small positive ε the augmented Galerkin charts, tangent projections and inverse differentials converge uniformly.
- **Theorem B — sharp point-set convergence and commuting limits.** In Sobolev order −h ≤ s < h, the Hausdorff distance to the union of reduced and frozen-fast orbits is comparable (matching bounds) to ε^λh + N^(s−h). Here λh = 2/3 in the locally affine case and min(h, 2/3) otherwise. No relative rate between ε↓0 and N→∞ is required for point-set convergence. At s=h the open manifold and the actual reached set behave differently.
- **Theorem C — noncommutation of geometric limits.** Pair the same physical slow entrance field and its Galerkin projection, compare full tangent spaces at their respective first hits of the same fast mean, and adjoin missing slow axes for a fair comparison. The worst projection gap tends to zero if N→∞ first, but to one in the reverse order, uniformly across the stated observation section. High-frequency nonlinear interactions can generate low-frequency components that dominate heat-attenuated tangent directions.
- **Selection and resolution.** The manuscript explains why a different, exactly prescribed translated elliptic entrance fails to admit the required C¹ continuation, even at fixed ε; it derives joint-rank criteria for its own selection. These criteria do not claim an optimal rank over all possible manifold selections or identification with the original split Lyapunov–Perron graphs. See §11 for scope.

The three results distinguish existence of an actual PDE manifold, metric approximation of its points, and convergence of its tangent geometry. They are proved for the specified model and selection, not arbitrary PDE bifurcations or all invariant-manifold choices.

## Read and reproduce

- [English paper (51 pages)](paper/fold.pdf) · [single-file LaTeX](paper/fold.tex)
- [Reproducibility checks](reproduction/README.md): standalone mathematical identity checks, finite numerical comparisons and schematic-geometry checks. These finite calculations complement but do not replace the proofs.
- `SHA256SUMS`: release file integrity. The paper is the exact frozen version. The mathematical statements and proofs were independently reviewed. The five principal theorems now have Lean proofs; see the verification details below.

## Formalization: five principal theorems

The [Lean project](formalization/) verifies the following five closed propositions in Fourier coordinates for the original reaction–diffusion PDE and its Galerkin truncations; rank zero in the formal source means the full PDE. The formalized conclusions are about the chosen family, with the original local and regularity hypotheses.

| Paper result | Lean declaration | Main mathematical content |
| --- | --- | --- |
| A | [`theorem_A`](formalization/Solution.lean#L75) | One family of critical charts, actual PDE passages and tracked invariant manifolds, plus uniform fixed-parameter convergence of the augmented charts and tangents. |
| B | [`theorem_B`](formalization/Solution.lean#L80) | Matching Galerkin and joint point-set error orders for graphs, reached sets and matched oriented arcs. |
| C | [`theorem_C`](formalization/Solution.lean#L85) | For the same family, the two iterated limits of the tangent-projection gap are 0 and 1. |
| 8.3 | [`theorem_8_3`](formalization/Solution.lean#L90) | Obstruction to a regular invariant level set through the prescribed translated elliptic entrance, with projection nonconvergence. |
| 10.6 | [`theorem_10_6`](formalization/Solution.lean#L93) | Necessary and sufficient strict rank threshold for both tangent tests in a rich admissible reaction class, including the critical equality and zero-ratio regimes. |

For Theorem B the sharp joint error, in the stated Sobolev range, is

$$
\varepsilon^{\lambda_h}+N^{s-h},
\qquad -h\le s<h,
$$

with $\lambda_h=2/3$ in the locally affine case and $\lambda_h=\min(h,2/3)$ otherwise.

For Theorem C let $G_N^\varepsilon$ denote the appropriate worst tangent-projection gap of the same selected family. Its two orders of limits differ:

$$
\lim_{\varepsilon\downarrow0}\lim_{N\to\infty}G_N^\varepsilon=0,
\qquad
\lim_{N\to\infty}\lim_{\varepsilon\downarrow0}G_N^\varepsilon=1.
$$

For Theorem 10.6, fix a rich admissible smooth reaction class, the interval length $L=\pi$, common sufficiently small sections and a common exponent selection $J$. Define $M(\varepsilon)=\mu_{J(\varepsilon)-1}$. Along a joint sequence $\varepsilon_j\downarrow0$, $N_j\to\infty$, each member admits a fixed positive sufficiently small test radius for which the corresponding uniform tangent error tends to zero **if and only if**

$$
(2h+2)\liminf_{j\to\infty}\frac{\log N_j}{M(\varepsilon_j)}>b_0.
$$

This equivalence holds separately for the projection gap and the relative generalized-inverse error. The neighborhood for the full graph and all same-mean competing equilibria is chosen uniformly across ranks for each member and selected chart, before rank tests. The threshold includes sharp failure regimes at equality and zero ratio, and applies to the stated selection rather than all possible slow manifolds.

**Verification.** All five actual proof declarations passed local Lean kernel, Con-Ron and NanoDa checks with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The pinned [official mechanical CI workflow](https://github.com/h-lu/pde-slow-manifold-double-limit-public/actions/workflows/lean.yml) tracks separate Comparator verification.

[Challenge](formalization/Challenge.lean) · [Statement](formalization/Statement.lean) · [Solution](formalization/Solution.lean) · [Formalization metadata](formalization/formalization.yaml).

## Citation

Haibo Lu (2026). *Galerkin limits of slow manifolds through a reaction–diffusion fold*. Preprint, Shanghai Institute of Technology. [DOI: 10.5281/zenodo.25656614](https://doi.org/10.5281/zenodo.25656614).

## License

Original manuscript, figures and associated original reproducibility materials: [CC BY 4.0](LICENSE-PAPER.md). Original Lean code: [Apache-2.0](LICENSE). Third-party works and dependencies retain their own rights. See [license scope](LICENSE-SCOPE.md).
