module
public import Solution.Lag.Absorb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incoming branch with a uniform tube at every rank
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

namespace BranchPlan
variable (h : BranchPlan h₀)

theorem left_le_fold (hx : x ∈ h.strip n) :
    h.left n x ≤ h.af n (tail x) := by
  rw [h.left_eq hx]
  exact sub_le_self _ (h.inverse n hx.2.1 (h.sqrt_mem hx)).1.1

theorem clipped_left (hx : x ∈ h.strip n) :
    h.clipped n (h.left n x) (tail x) = x 0 := by
  rw [clipped,min_eq_left (h.left_le_fold hx),h.left_root hx]

theorem left_lower (hx : x ∈ h.strip n) (hb : x 0 ≤ p.b) :
    ub p - h.launchSlope*‖tail x‖ ≤ h.left n x := by
  have hi := (h.entry n hx.2.1).1
  have hl := h.launch_left hi
  have ht : tail (atBase p (tail x)) = tail x := tail_vOf _ _
  rw [atBase,vOf,add_sub_cancel_left,norm_ext] at hl
  refine (show ub p-h.launchSlope*‖tail x‖ ≤ h.left n (atBase p (tail x)) by
    unfold atBase vOf; linarith [(abs_le.mp hl).1]).trans ?_
  by_contra! hy
  have h₁ := (h.left_inside hi).trans_le h.withinA
  have h₂ := (h.left_inside hx).trans_le h.withinA
  have he := h.left_le_fold hi
  rw [ht] at he
  have hg := h.left_growth n hx.2.1 h₁ h₂ hy.le he
  have hh := h.left_root hi
  rw [ht,show atBase p (tail x) 0 = p.b from vOf_zero_apply _ _] at hh
  rw [hh,h.left_root hx] at hg
  linarith only [hg,hb,mul_pos (half_pos h.cpos) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy.ne))]

end BranchPlan

structure ReducedProfile (q : PreparedModel p) (n : ℕ) (w₀ : W) (T : ℝ) (Z : Path) : Prop where
  time : T = (q.κ n).T w₀
  path : Z = incoming (q.κ n) w₀
  reduced : Reduced p n (q.branch.box q.small q.large) (q.κ n) w₀
  on_branch : ∀ t ∈ Icc 0 T, (Z t).snd ∈ q.branch.strip n
  formula : ∀ t, (Z t).fst = q.branch.field n (Z t).snd
  fixed : ∀ t ∈ Icc 0 T, P n (Z t).snd = (Z t).snd
  clock : ∀ t ∈ Icc 0 T, bMean (Z t) = p.b-t
  end_point : q.branch.gap n (Z T).snd = 0

theorem PreparedModel.profile (q : PreparedModel p) (hw : w₀ ∈ ballN n q.R) :
    ReducedProfile q n w₀ ((q.κ n).T w₀) (incoming (q.κ n) w₀) := by
  obtain ⟨v,hv,ht⟩ := q.series.path n w₀ hw
  have hr : Reduced p n (q.branch.box q.small q.large) (q.κ n) w₀ := by
    rw [q.series.crit n]; exact v.reduced hv ht _ _
  refine ⟨rfl,rfl,hr,?_,?_,?_,?_,?_⟩
  · simp only [incoming,pt_snd,hv,ht]
    exact fun _ => v.in_strip
  · intro t
    rw [q.series.crit n]; rfl
  · simp only [incoming,pt_snd,hv,ht]
    exact fun _ hs => v.active (v.within hs)
  · simp only [incoming,bMean,pt_snd,hv,ht]
    exact fun _ hs => v.coordinate (v.within hs)
  · simp only [incoming,pt_snd,hv,ht]
    exact v.terminal

theorem PreparedModel.small_profile (q : PreparedModel p) (hδ : 0 < δ₀) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ n, ∀ w₀ ∈ ballN n r,
      ∀ t ∈ Icc 0 ((q.κ n).T w₀), ‖labelPath (incoming (q.κ n) w₀) t‖ < δ₀ := by
  obtain ⟨C,hC,hh⟩ := q.branch.fluctuation (δ := q.δ)
  filter_upwards [tiny_mul C hδ,Ioc_mem_nhdsGT q.series.radius] with r hr hR n w₀ hw
  obtain ⟨v,hv,ht⟩ := q.series.path n w₀ ⟨hw.1,hw.2.trans_le hR.2⟩
  simp only [labelPath,incoming,pt_snd,hv,ht]
  intro t hx
  rw [v.tail_eq (v.within hx)]
  exact ((norm_tail_le _).trans (hh n w₀ v _ (v.within hx))).trans_lt
    ((mul_lt_mul_of_pos_left hw.2 hC).trans hr)

end FoldManifolds
