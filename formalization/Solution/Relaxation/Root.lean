module
public import Solution.Relaxation.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The weak-to-strong modulus of equilibria near the initial root
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {g₀ : ℝ → ℕ → W → W}
variable {U V₀ L₀ F₀ B B₁ B₂ H₂ R₂ R₃ Λ₀ : ℝ} {f₀ f₁ g₁ : ℝ → X}

structure RootModulus (p : Data) (K b δ D₀ : ℝ) : Prop where
  positive : 0 < D₀
  gap : 0 < δ
  estimate : ∀ {n : ℕ} {x y x' y' : X}, Elliptic p n x y → Elliptic p n x' y' →
    pt x y ∈ fieldRegion K b 0 → pt x' y' ∈ fieldRegion K b 0 →
    ‖pt x y-rootState p‖ ≤ δ → ‖pt x' y'-rootState p‖ ≤ δ →
    ‖x-x'‖ ≤ D₀*‖lower p (roughOrder p) (y-y')‖

theorem nearby_components (h : ‖pt x y-rootState p‖ ≤ δ) :
    ‖x-flat (ub p)‖ ≤ δ ∧ ‖y-flat p.b‖ ≤ δ :=
  ⟨(WithLp.norm_fst_le _ _).trans h,(WithLp.norm_snd_le _ _).trans h⟩

theorem ForceJets.root_modulus (h : ForceJets p l K b C M) (hs : Sections p) :
    ∃ D₀, ∀ᶠ δ in 𝓝[>] (0:ℝ), RootModulus p K b δ D₀ := by
  obtain ⟨r,hr⟩ := hs.root_patch h.order h.length h.alg
  have hv : ∃ ρ > 0, (roughOrder p < -p.h → AffinePatch p ρ) := by
    by_cases ha : Affine p
    · obtain ⟨ρ,hρ,hp⟩ := ha
      exact ⟨ρ,hρ,fun _ => hp⟩
    refine ⟨1,one_pos,fun hi => False.elim ?_⟩
    rw [roughOrder,FoldManifolds.exponent,βh,ite_eq_right ha] at hi
    linarith [(min_le_left (min p.h 1) (2/3)).trans (min_le_left _ _)]
  obtain ⟨ρ,hρ,hp⟩ := hv
  let D := max (rootGap p+|qb p|) (productScale (extraData p) * slopeExtra p l b C)
  have hD : 0 < D := lt_max_of_lt_left (add_pos_of_pos_of_nonneg hr.gap (abs_nonneg _))
  refine ⟨rootGain p D,?_⟩
  filter_upwards [self_mem_nhdsWithin,tiny_mul K hρ,tiny_mul 2 hr.pos] with δ hδ h₁ h₂
  have hg := hr.gap
  have hk := zero_le_one.trans h.alg.1
  have hi := roughOrder_le h.order
  refine ⟨by unfold rootGain; positivity,hδ,?_⟩
  intro n x y x' y' he he' hw hw' ht ht'
  obtain ⟨hx,hy⟩ := nearby_components ht
  obtain ⟨hx',hy'⟩ := nearby_components ht'
  have hn {x : X} (hx : ‖x-flat (ub p)‖ ≤ δ) :
      pt x y ∈ ball (rootState p) r := by
    rw [mem_ball,dist_eq_norm,rootState,pt_sub]
    exact (norm_pt_le _ _).trans_lt (by linarith)
  refine hr.inverse he he' (hn hx) (hn hx') ⟨roughOrder_low h.order,hi⟩ ?_
  rcases le_or_gt (-p.h) (roughOrder p) with ha|ha
  · have hb := hr.bound _ (hn hx') _ (show pt x' y' ∈ ball (rootState p) r by
      rw [mem_ball,dist_eq_norm]; exact ht'.trans_lt (by linarith [show 0 < δ from hδ]))
      _ ⟨ha,hi⟩
    rw [pt_fst,pt_fst,pt_snd,pt_snd,sub_self,lower_zero p hi,norm_zero,mul_zero,zero_add] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  rw [h.affine_product (x := x') (y := y) (z := y') (hp ha) ⟨hw'.1,hw.2⟩ hw'
    ((mul_le_mul_of_nonneg_left hx' hk).trans_lt h₁)
    ((mul_le_mul_of_nonneg_left hy hk).trans_lt h₁)
    ((mul_le_mul_of_nonneg_left hy' hk).trans_lt h₁)]
  have hlow : -(p.h+1) ≤ roughOrder p := by
    unfold roughOrder; linarith [h.order,exponent_top p]
  exact ((h.slope_extra he' hw').multiplier h.order h.length ⟨hlow,hi⟩ _).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))


end FoldManifolds
