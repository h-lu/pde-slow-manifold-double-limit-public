module
public import Solution.FixedPath.Inputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive travel times at all ranks under the prescribed exponent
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

theorem PricedCharts.remainder_lip (h : PricedCharts p l K b C M H₀ a T c δ S)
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

theorem FixedStopped.control
    (h : FixedStopped (chosen p B₀ R₀) q.l q.K q.b q.C q.M H₀ a T c δ S g₀)
    (hr : j₀.Room B₀ R₀) (he : e ∈ Ioc 0 S.ε₀) (hh : j₀.Step a e) (n : ℕ) :
    j₀.Chart R₀ e n ((stoppedFamily (chosen p B₀ R₀) S g₀).m e n) := by
  let p' := chosen p B₀ R₀
  let f := (stoppedFamily p' S g₀).m e n
  obtain ⟨hD,ht,hf⟩ := j₀.small e hh.time
  obtain ⟨c₁,_,_,_,hp⟩ := h.passage.local_graph
  have hl : LocalPassage p' n e c₁ f := (hp _ he n).1
  have hc := h.recovery he n
  have hR : 0 < R₀ := h.root.radius
  have hn : 0 ≤ launchCost p' q.l q.b q.C :=
    mul_nonneg (Real.exp_pos _).le (by linarith [hc.root.lip])
  have hw' {w} (hw : w ∈ ballN n R₀) : w ∈ ballN n (2*p'.r) :=
    ⟨hw.1,by change ‖w‖ < 2*R₀; linarith [hw.2]⟩
  have hd {w} (hw : w ∈ ballN n R₀) :
      ‖lead p' n e (S.m e n) w 0-rootState p'‖+3*‖w‖ ≤ j₀.β := by
    have hi := hc.launch (hw' hw).2 (h.origin _ he n) (h.start e he).2.1.2.1
    have hs := (mul_le_mul_of_nonneg_left hw.2.le (add_nonneg hn (by norm_num : (0:ℝ) ≤ 3))).trans
      hr.start
    linarith only [hi,hs,hh.margin]
  refine ⟨hD,fun w hw => ?_,fun w hw => ?_⟩
  · obtain ⟨_,_,hv,hv',_,hfirst,_⟩ := hl.2.2.2.1 w hw
    have hy := hc.lead_extended (hw' hw).2
    obtain ⟨t,u,hy'⟩ := hf n (lead p' n e (S.m e n) w) hy
      ((le_add_of_nonneg_right (show 0 ≤ 3*‖w‖ by positivity)).trans (hd hw))
    refine hy'.end_near j₀.stage.width j₀.stage.wave j₀.negative hfirst hv.le hr.small hr.margin
      (fun _ hx => (hc.distance (Icc_subset_Icc_right hv'.le hx) (hw' hw)).trans
        (mul_le_mul_of_nonneg_left hw.2.le (by norm_num))) ?_
    intro v h₁ u h₂
    have hx : v ∈ Icc 1 (horizon p' e) := ⟨ht.trans h₁.1,h₁.2.trans hv'.le⟩
    exact (h.remainder_lip he (hw' hw) hx ⟨h₂.1,h₂.2.trans hv'.le⟩).trans
      (mul_le_mul_of_nonneg_right hh.tiny (sub_nonneg.mpr h₂.1))
  · obtain ⟨_,_,hy,_,hs,_⟩ := hl.2.2.2.2 _ (hl.entrance_mem hw)
    have h₀ : entranceOrbit f w 0 = (S.m e n).ψ (par 0 w) := hy.orbit_start
    have hi : ‖entranceOrbit f w 0-rootState p‖ ≤ j₀.β := by
      rw [h₀]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (lead p' n e (S.m e n) w 0) _).trans
        ((add_le_add (hc.distance (left_mem_Icc.mpr hc.horizon_pos.le) (hw' hw)) le_rfl).trans
          (by rw [add_comm]; exact hd hw))
    obtain ⟨t,u,ht'⟩ := hf n (entranceOrbit f w) hy.2.2.2 hi
    exact ⟨u,ht'.first.unique hs.2 ▸ ht'⟩


end FoldManifolds
