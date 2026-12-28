module
public import Solution.Alignment.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameter choice made before the entrance radius, ranks and observation orders
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}

structure PathBounds (z : Corridor q) where
  a : ℝ
  r : ℝ
  D₀ : ℝ
  width : ℝ
  c : ℝ
  P₀ : ℝ
  N : ℝ
  H : ℝ
  β : ℝ
  E₀ : ℝ
  age : 0 < a
  band : 8*a < p.b/4
  negative : D₀ < -ub p
  radius : 0 < β
  time : 0 < E₀
  stage : MatchScale z a r D₀ width c P₀ N H
  small : ∀ e ∈ Ioc 0 E₀, e ≤ D₀ ∧ 1 ≤ 3*a/e ∧ AllFlights z a r D₀ width β e

theorem Corridor.path_bounds (z : Corridor q) {P : ℝ → ℝ → ℝ → Prop}
    (hP : ∀ᶠ D₀ in 𝓝[>] (0:ℝ), ∀ a > 0, 8*a < p.b/4 →
      ∀ᶠ r in 𝓝[>] (0:ℝ), P D₀ a r) :
    ∃ w : PathBounds z, P w.D₀ w.a w.r := by
  obtain ⟨c,hc⟩ := q.block.tests.sections.strip_gain q.l q.b q.C
  obtain ⟨P₀',N,H,hb⟩ := z.balance
  obtain ⟨D₀,hg,hD,hh,hh'⟩ := (hc.and ((show ∀ᶠ D in 𝓝[>] (0:ℝ), D < -ub p from
    (eventually_lt_nhds (neg_pos.mpr q.block.tests.sections.negative)).filter_mono
      nhdsWithin_le_nhds).and ((z.launch (ι := 1) ⟨one_pos,le_rfl⟩).and hP))).exists
  obtain ⟨a,s,γ,h⟩ := hh
  obtain ⟨r,hw,hr,hpos,hq⟩ := (h.uniform.and ((hb.margin h.age (le_refl 1)).and
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      (hh' a h.age h.band.time.2)))).exists
  obtain ⟨β,hβ,hβ'⟩ := hw
  obtain ⟨E,hE,he⟩ := ((show ∀ᶠ E in 𝓝[>] (0:ℝ), 0 < E from self_mem_nhdsWithin).and
    (eventually_smaller ((show ∀ᶠ e in 𝓝[>] (0:ℝ), e ≤ D₀ from
      (eventually_le_nhds h.distance).filter_mono nhdsWithin_le_nhds).and
        (((show ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioc 0 (3*a) from
          Ioc_mem_nhdsGT (by linarith [h.age]))).and hβ')))).exists
  refine ⟨⟨a,r,D₀,1,c,P₀',N,H,β,E,h.age,h.band.time.2,hD,hβ,hE,⟨hr,hg,h.age,hpos⟩,
    fun e hi => ?_⟩,hq⟩
  obtain ⟨hd,ht,hf⟩ := he e hi
  exact ⟨hd,(one_le_div hi.1).mpr ht.2,hf⟩

theorem Corridor.paths (z : Corridor q) : Nonempty (PathBounds z) :=
  (z.path_bounds (P := fun _ _ _ => True) (Eventually.of_forall fun _ _ _ _ =>
    Eventually.of_forall fun _ => trivial)).nonempty

end FoldManifolds

