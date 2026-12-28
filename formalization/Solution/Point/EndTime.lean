module
public import Solution.Point.Ends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Terminal time estimates for the charts with fixed labels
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

def fixedPath (f : Frame) (w : W) : Path := fun t => f.ψ (par t w)

theorem Flight.end_near (h : Flight z a r D₀ ι e n Y t u)
    (hι : ι ≤ 1) (h₁ : speedBound p q.l q.b q.C a r ≤ 1)
    (hD : D₀ < -ub p) (hh : First (aMean ∘ Z) 0 t' p.ρ)
    (hp : 0 ≤ t') (hδ : δ < p.ρ) (hδ' : p.ρ+δ < z.d)
    (hd : ∀ v ∈ Icc 0 t', ‖Z v-Y v‖ ≤ δ)
    (hr : ∀ v ∈ Icc (3*a/e) t', ∀ w ∈ Icc v t',
      ‖(Z w-Y w)-(Z v-Y v)‖ ≤ z.c/2*e*(w-v)) :
    EndControl p a e (endFactor z) t' Z := by
  have hz : aMean (Z t') = p.ρ := hh.2.1
  have hx : 0 ≤ aMean (Y t') := by
    have hi := (aMean_difference _ _).trans (hd _ (right_mem_Icc.mpr hp))
    linarith only [(abs_le.mp hi).2,hz,hδ]
  have hu : t' ≤ u := by
    by_contra! ha
    have hi : u ∈ Icc 0 t' := ⟨(h.exit.1.trans h.exit.2).le,ha.le⟩
    have hf := (aMean_difference _ _).trans (hd _ hi)
    have hy : aMean (Z u) ≤ p.ρ := hh.closed_le hi
    linarith only [(abs_le.mp hf).1,hδ',h.beyond,hy]
  have ht : 3*a/e ≤ t' := by
    by_contra! he
    exact (h.initial_negative hD ⟨hp,he.le.trans
      (div_le_div_of_nonneg_right (by linarith [h.age]) h.rate.le)⟩).not_ge hx
  exact h.end_control hι h₁ ⟨ht,hu⟩ hz hr

theorem EmbeddedCharts.remainder_lip (h : EmbeddedCharts p l K b C M a T c δ S)
    (he : e ∈ Ioc 0 S.ε₀) (hw : w₀ ∈ ballN n (2*p.r))
    (hv : v ∈ Icc 1 (horizon p e)) (hu : u ∈ Icc v (horizon p e)) :
    ‖(fixedPath (S.m e n) w₀ u-lead p n e (S.m e n) w₀ u)-
      (fixedPath (S.m e n) w₀ v-lead p n e (S.m e n) w₀ v)‖ ≤ e^10*(u-v) := by
  let G := remainder p n e (S.m e n) (J p e)
  have hd (t) (ht : t ∈ Icc v u) :
      HasDerivAt (fun t => G (par t w₀)) (fderiv ℝ G (par t w₀) (par 1 0)) t ∧
      ‖fderiv ℝ G (par t w₀) (par 1 0)‖ ≤ e^10 := by
    have hi := hv.1.trans ht.1
    have hx : par t w₀ ∈ cylinder n (horizon p e) (2*p.r) :=
      ⟨⟨zero_le_one.trans hi,ht.2.trans hu.2⟩,hw⟩
    obtain ⟨hs,hr,_⟩ := h.tail he n _ hx _ le_rfl
    have hj := ((h.start _ he).1.small h.exponent.le ⟨he.1,he.2.trans h.small.2.le⟩).1
    rw [logLoss,← mul_assoc] at hj
    exact ⟨(hs.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (par_hasDerivAt t w₀),
      (hr hi).trans hj⟩
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun t => fderiv ℝ G (par t w₀) (par 1 0))
    (fun _ ht => (hd _ ht).1.hasDerivWithinAt)
    (fun _ ht => (hd _ (Ico_subset_Icc_self ht)).2) u (right_mem_Icc.mpr hu.1)
  have hi (t) (ht : t ∈ Icc 1 (horizon p e)) :
      fixedPath (S.m e n) w₀ t-lead p n e (S.m e n) w₀ t =
        G (par t w₀)+slowAxis (w₀-activeLow p n e w₀) := by
    rw [fixedPath,(h.recovery he n).identity (Icc_subset_Icc_left zero_le_one ht) hw,
      add_assoc,add_sub_cancel_left]
  rw [hi _ (Icc_subset_Icc_left hv.1 hu),hi _ hv,add_sub_add_right_eq_sub]
  exact hh

end FoldManifolds
