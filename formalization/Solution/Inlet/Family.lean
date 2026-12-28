module
public import Solution.Inlet.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An entire chart family with a common singular pairing bound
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
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}

def Paired (p : Data) (S : Family) : Prop :=
  ∃ C > 0, ∀ e ∈ Ioc 0 S.ε₀, ∀ n, ∀ w ∈ ballN n p.r,
    ArcPairing (C*delay p e) (gamma (S.m e n) w) (singularArc p (S.crit n) w)

structure PairedPaths (j₀ : PathBounds z) (B₀ R₀ : ℝ) (S : Family) : Prop extends
    ControlledPaths j₀ B₀ R₀ S where
  pair : Paired (chosen p B₀ R₀) S

theorem Paired.narrow (h : Paired p S) (hE : E₀ ≤ S.ε₀) : Paired p (S.narrow E₀) := by
  obtain ⟨C,hC,hh⟩ := h
  exact ⟨C,hC,fun e he => hh e (Ioc_subset_Ioc_right hE he)⟩

theorem PairedPaths.narrow (h : PairedPaths j₀ B₀ R₀ S) (hE : E₀ ∈ Ioc 0 S.ε₀) :
    PairedPaths j₀ B₀ R₀ (S.narrow E₀) :=
  ⟨h.toControlledPaths.narrow hE,h.pair.narrow hE.2⟩

theorem Corridor.arcPrice_pos (z : Corridor q) (c : ℝ) (hA : 0 < A) : 0 < z.arcPrice A c := by
  have hi : 0 < z.joinPrice A := add_pos_of_pos_of_nonneg hA
    (mul_nonneg (by linarith [q.block.tests.sections.slope]) (div_pos hA z.positive).le)
  exact add_pos one_pos (hi.trans_le (le_max_left _ _))

theorem ControlledPaths.paired (h : ControlledPaths j₀ B₀ R₀ S)
    {j₁ : ComparisonPlan j₀} (ht : j₁.tube R₀) :
    ∀ᶠ E₀ in 𝓝[>] (0:ℝ), PairedPaths j₀ B₀ R₀ (S.narrow E₀) := by
  obtain ⟨c,_,C,hC,hm⟩ := h.passage.local_graph
  filter_upwards [Ioc_mem_nhdsGT h.small,eventually_smaller (j₁.small_times C)] with E₀ hE hh
  refine ⟨h.narrow hE,z.arcPrice (j₁.price C) j₁.c,z.arcPrice_pos _ (j₁.price_pos hC),?_⟩
  intro e he n w hw
  obtain ⟨he',hs⟩ := hh _ he
  have hi := Ioc_subset_Ioc_right hE.2 he
  obtain ⟨hp,hg⟩ := hm _ hi n
  rw [h.series] at hg
  have hb := j₁.pair ht hw hC (h.paths _ hi n) hp hg he' hs
  rw [← h.series] at hb
  exact hb

theorem PreparedModel.paired (q : PreparedModel p)
    {u : ChartPlan {p with B := B₀} C₀}
    (h : PlanInput {p with B := B₀} q.l q.K q.b q.C q.M q.cost C₀ q.κ) :
    ∀ᶠ R₀ in 𝓝[>] (0:ℝ), ∃ S, S.C₀ = C₀ ∧
      ∃ (z : Corridor q) (j₀ : PathBounds z), PairedPaths j₀ B₀ R₀ S := by
  obtain ⟨z⟩ := q.corridor
  obtain ⟨j₀,j₁⟩ := z.comparison_plan
  obtain ⟨j₁⟩ := j₁
  filter_upwards [q.tracked (u := u) h,j₀.room B₀,j₁.tubes] with r hr hp ht
  obtain ⟨S,hs,hh⟩ := hr
  obtain ⟨D,hD⟩ := (hh.control hp).exists
  obtain ⟨E,hE⟩ := (hD.paired ht).exists
  exact ⟨(S.narrow D).narrow E,hs,z,j₀,hE⟩

end FoldManifolds
