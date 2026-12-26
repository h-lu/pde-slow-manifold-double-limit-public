# Galerkin limits of slow manifolds through a reaction–diffusion fold

**Haibo Lu · Shanghai Institute of Technology · December 2026**

[![Paper](https://img.shields.io/badge/Paper-PDF-blue)](paper/fold.pdf) [![License: CC BY 4.0](https://img.shields.io/badge/License-CC%20BY%204.0-lightgrey.svg)](LICENSE.md) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25656614.svg)](https://doi.org/10.5281/zenodo.25656614)

[Zenodo preprint and reproduction archive](https://doi.org/10.5281/zenodo.25656614) · Hexagon submission 2612.08376 (received; publication pending).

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
- `SHA256SUMS`: release file integrity. The paper is the exact frozen version. The mathematical statements and proofs were independently internally reviewed; Lean formalization is not yet complete. No Palomar registration is claimed.

## Citation

Haibo Lu (2026). *Galerkin limits of slow manifolds through a reaction–diffusion fold*. Preprint, Shanghai Institute of Technology. [DOI: 10.5281/zenodo.25656614](https://doi.org/10.5281/zenodo.25656614).

## License

Original manuscript, figures and associated original reproducibility materials: [CC BY 4.0](LICENSE.md). Third-party works cited in the bibliography retain their own rights. No third-party source or unpublished review history is included.
