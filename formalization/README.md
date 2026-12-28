# Lean formalization

The statement surface is [Challenge.lean](Challenge.lean), with five named proof holes intentionally reserved for comparison. Exact mathematical definitions in [Statement.lean](Statement.lean) are identical to the Challenge definitions. [Solution.lean](Solution.lean) supplies all five proofs from 1,210 auxiliary modules in `Solution/`.

This formalization uses Lean 4.36.0 and the pinned Mathlib revision in [lakefile.toml](lakefile.toml). Run `lake build` from this directory to compile the project. The parent repository's official reusable CI workflow provides the separate protected statement/proof comparison and independent verification.

The five actual exported proof terms were checked locally by Lean checker, Con-Ron and NanoDa; the only axioms used by the Solution targets are `propext`, `Classical.choice`, and `Quot.sound`. See the parent README for the mathematical scope.
