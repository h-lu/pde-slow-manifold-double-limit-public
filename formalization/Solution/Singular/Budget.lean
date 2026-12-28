module
public import Solution.Singular.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single feedback budget, independent of rank and entrance label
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
variable {f₀ f₁ : ℝ → X}
variable {h₀ : FrozenPlan p K} {h : BranchPlan h₀} {U₀ V₀ d₀ B₀ E₀ Q₀ : ℝ}
variable {w₀ w₁ : W} {k₀ : Critical} {δ₀ : ℝ}

namespace PreparedModel
variable (q : PreparedModel p)

def lagCost := compositionLip p q.b q.C q.l*(q.block.C+1)
def sourcePrice := compositionBound p q.b q.C q.l + compositionLip p q.b q.C q.l*q.gapGain
def timePrice (c : ℝ) := sweepGain q.branch c q.meanGain
def slowPrice (A c : ℝ) := 2*Real.exp (q.lagCost*(2*p.b))*
  (A+(2*p.b*q.sourcePrice+q.lagCost*(24*q.block.A*q.timePrice c)))

theorem lagCost_nn : 0 ≤ q.lagCost :=
  mul_nonneg (compositionLip_nonneg _ _ _ _) (add_nonneg q.graph_nn one_pos.le)

theorem sourcePrice_nn : 0 ≤ q.sourcePrice :=
  add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (compositionLip_nonneg _ _ _ _) q.gapGain_pos.le)

theorem timePrice_pos (hc : 0 < c) : 0 < q.timePrice c :=
  sweepGain_pos _ hc q.meanGain_pos

theorem slowPrice_pos (hc : 0 < c) (hA : 0 < A) : 0 < q.slowPrice A c := by
  have := q.sourcePrice_nn
  have := q.lagCost_nn
  have := q.block.apos
  have := q.domain.entry
  have := q.timePrice_pos hc
  unfold slowPrice
  positivity

end PreparedModel

structure LagRoom (q : PreparedModel p) (R c : ℝ) : Prop extends SignedRange q.branch R c where
  half : q.branch.verticalCost R ≤ 1/2
  feedback : feedbackSlope q.block.A q.lagCost (2*p.b)*q.branch.verticalCost R ≤ 1

theorem PreparedModel.lag_room (q : PreparedModel p) : ∃ R c, LagRoom q R c := by
  obtain ⟨c,_,hc⟩ := q.branch.signed_range
  obtain ⟨R,hr,hm,hl⟩ := (hc.and (q.branch.feedback q.lagCost (2*p.b))).exists
  exact ⟨R,c,hr,hm,hl⟩

theorem age_retime (he : 0 < e) (hT : e*u ≤ T) (hs : s ∈ Icc (a/e) u) :
    e*s ∈ Icc a T :=
  ⟨by linarith only [(div_le_iff₀ he).mp hs.1],(mul_le_mul_of_nonneg_left hs.2 he.le).trans hT⟩

theorem RegularBranch.fit (m₀ : RegularBranch q n a R w₀ T Z)
    (he : 0 < e) (hH : 0 < H) (hu : 5*a/e ≤ u) (hT : e*u ≤ T) :
    ClockFit q.branch n R H e (5*a/e) u (retime e Z) := by
  have hi (s) (hs : s ∈ Icc (5*a/e) u) : e*s ∈ Icc (2*a) T :=
    Icc_subset_Icc_left (by linarith [m₀.age]) (age_retime he hT hs)
  have hp : 0 ≤ 5*a/e := div_nonneg (by linarith [m₀.age]) he.le
  refine ⟨m₀.radius,m₀.weak,hH,he,hu,aMeanCL.continuous.comp_continuousOn
    ((m₀.retimed_cont he hT).mono (Icc_subset_Icc_left hp)),
    fun _ hs _ ht hst => m₀.strictly.monotoneOn (hi _ hs) (hi _ ht)
      (mul_le_mul_of_nonneg_left hst he.le),fun _ hs => m₀.inside (m₀.later (hi _ hs)),
    fun _ hs => m₀.label _ (m₀.later (hi _ hs)),?_,?_⟩
  · intro s hs t ht
    have hh := m₀.speed _ (hi _ ht) _ (hi _ hs)
    rw [← mul_sub,abs_mul,abs_of_pos he] at hh
    exact hh
  · intro s hs
    change |q.branch.clipped n (aMean (Z (e*s))) (labelPath Z (e*s)) - (p.b-e*s)| ≤ H
    rw [m₀.exact_clock (m₀.later (hi _ hs)),sub_self,abs_zero]
    exact hH.le

namespace Flight
variable (m₀ : Flight z a r D₀ ι e n Y t u) (m₁ : SweepRoom q D₀ a r R c)
include m₀

theorem mid (hs : s ∈ Icc (5*a/e) u) : s ∈ Icc (4*a/e) u :=
  Icc_subset_Icc_left (div_le_div_of_nonneg_right (by linarith [m₀.age]) m₀.rate.le) hs

theorem linear_delay : e ≤ delay p e :=
  (foldScale_order p ⟨m₀.rate,m₀.parameter⟩).1.trans
    (foldScale_order p ⟨m₀.rate,m₀.parameter⟩).2

include m₁

theorem fit (hr : LagRoom q R c) (he : SweepTime q a c e) (hv : v ∈ Icc (5*a/e) u) :
    ClockFit q.branch n R (q.timePrice c*delay p e) e (5*a/e) v Y := by
  have hh := m₀.sweep m₁ he.decay
  have hi : Icc (5*a/e) v ⊆ Icc (5*a/e) u := Icc_subset_Icc_right hv.2
  have h₀ : Icc (5*a/e) v ⊆ Icc (4*a/e) u := fun _ hs => m₀.mid (hi hs)
  refine ⟨hr.radius,hr.half,mul_pos (q.timePrice_pos hr.positive)
    (m₀.rate.trans_le m₀.linear_delay),m₀.rate,hv.1,hh.curve.value.mono h₀,hh.mean.mono h₀,
    fun _ hs => hh.size _ (h₀ hs),fun _ hs => hh.wave _ (h₀ hs),
    fun _ hs _ ht => hh.speed _ (h₀ ht) _ (h₀ hs),fun _ hs => ?_⟩
  exact (m₀.clock_error m₁ he (hi hs)).trans (mul_le_mul_of_nonneg_left
    (foldScale_order p ⟨m₀.rate,m₀.parameter⟩).2 (q.timePrice_pos hr.positive).le)

end Flight

end FoldManifolds

