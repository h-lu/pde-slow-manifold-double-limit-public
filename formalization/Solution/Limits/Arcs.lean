module
public import Solution.Limits.Healthy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered arcs and the Hausdorff distance of their actual unions
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {s c : ℝ} {n : ℕ} {w : W} {f g : Arc} {F₁ F₂ : W → Arc}

theorem ordered_nonneg (p : Data) (s : ℝ) (f g : Arc) : 0 ≤ ordered p s f g := by
  apply Real.sInf_nonneg
  rintro _ ⟨π,_,rfl⟩
  exact Real.sSup_nonneg fun _ ⟨t,ht⟩ => ht ▸ norm_nonneg _

theorem matched_nonneg (p : Data) (s : ℝ) (n : ℕ) (F₁ F₂ : W → Arc) :
    0 ≤ matched p s n F₁ F₂ := by
  apply Real.sSup_nonneg
  rintro _ ⟨w,_,rfl⟩
  exact ordered_nonneg _ _ _ _

theorem ordered_le {π : unitInterval ≃ₜ unitInterval} (hm : StrictMono π)
    (h : ∀ t, ‖obs p s (f t) - obs p s (g (π t))‖ ≤ c) : ordered p s f g ≤ c := by
  unfold ordered
  refine le_trans (b := sSup (range fun t => ‖obs p s (f t) - obs p s (g (π t))‖))
    (csInf_le ?_ ⟨π,hm,rfl⟩) (csSup_le (range_nonempty _) ?_)
  · refine ⟨0,?_⟩
    rintro _ ⟨φ,_,rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨t,rfl⟩
    exact norm_nonneg _
  · rintro _ ⟨t,rfl⟩
    exact h t

theorem ordered_le_id (h : ∀ t, ‖obs p s (f t) - obs p s (g t)‖ ≤ c) :
    ordered p s f g ≤ c := ordered_le (π := Homeomorph.refl _) (fun _ _ h => h) h

theorem ordered_lower {B : ℝ} (hb : ∀ t u, ‖obs p s (f t) - obs p s (g u)‖ ≤ B)
    (h : ∀ π : unitInterval ≃ₜ unitInterval, StrictMono π →
      ∃ t, c ≤ ‖obs p s (f t) - obs p s (g (π t))‖) : c ≤ ordered p s f g := by
  apply le_csInf
  · exact ⟨_,Homeomorph.refl _,fun _ _ h => h,rfl⟩
  rintro _ ⟨π,hm,rfl⟩
  obtain ⟨t,ht⟩ := h π hm
  refine ht.trans (le_csSup ⟨B,?_⟩ (mem_range_self t))
  rintro _ ⟨z,rfl⟩
  exact hb z (π z)

theorem matched_le (hc : 0 ≤ c)
    (h : ∀ w : W, ‖w‖ < p.r → ordered p s (F₁ (clip n w)) (F₂ w) ≤ c) :
    matched p s n F₁ F₂ ≤ c := by
  refine Real.sSup_le ?_ hc
  rintro _ ⟨w,hw,rfl⟩
  exact h w (mem_ball_zero_iff.mp hw)

theorem arcs_bounded (hs : s ≤ p.h)
    (hf : healthy (unionArcs p n F₁)) (hg : healthy (unionArcs p pde F₂)) :
    ∃ B, ∀ w : W, ‖w‖ < p.r → ∀ t u,
      ‖obs p s (F₁ (clip n w) t) - obs p s (F₂ w u)‖ ≤ B := by
  obtain ⟨B₁,h₁⟩ := isBounded_iff_forall_norm_le.mp (hf.obs_image hs).2
  obtain ⟨B₂,h₂⟩ := isBounded_iff_forall_norm_le.mp (hg.obs_image hs).2
  refine ⟨B₁+B₂,fun w hw t u => (norm_sub_le _ _).trans (add_le_add ?_ ?_)⟩
  · exact h₁ _ (mem_image_of_mem _ (unionArcs_mem (clip_mem_ballN n hw) t))
  · exact h₂ _ (mem_image_of_mem _ (unionArcs_mem ⟨clip_pde _,hw⟩ u))

theorem ordered_le_matched (hs : s ≤ p.h)
    (hf : healthy (unionArcs p n F₁)) (hg : healthy (unionArcs p pde F₂)) (hw : ‖w‖ < p.r) :
    ordered p s (F₁ (clip n w)) (F₂ w) ≤ matched p s n F₁ F₂ := by
  obtain ⟨B,hB⟩ := arcs_bounded hs hf hg
  refine le_csSup ⟨B,?_⟩ (mem_image_of_mem _ (mem_ball_zero_iff.mpr hw))
  rintro _ ⟨x,hx,rfl⟩
  exact ordered_le_id fun t => hB x (mem_ball_zero_iff.mp hx) t t

/-- All monotone reparametrizations are allowed. Surjectivity alone suffices
to cover every point in the second union. -/
theorem hd_le_matched (hs : s ≤ p.h)
    (hf : healthy (unionArcs p n F₁)) (hg : healthy (unionArcs p pde F₂)) :
    hd p s (unionArcs p n F₁) (unionArcs p pde F₂) ≤ matched p s n F₁ F₂ := by
  obtain ⟨B,hB⟩ := arcs_bounded hs hf hg
  apply hausdorffDist_le_of_infDist (matched_nonneg _ _ _ _ _)
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,t,rfl⟩ := mem_iUnion₂.mp hv
    refine le_trans ?_ (ordered_le_matched hs hf hg hw.2)
    rw [← hw.1] -- retained inputs are their own projections
    have hm := clip_mem_ballN n hw.2
    refine ordered_lower (hB _ hm.2) (fun π _ => ⟨t,?_⟩)
    rw [clip_idem,← dist_eq_norm]
    exact infDist_le_dist_of_mem (mem_image_of_mem _
      (unionArcs_mem ⟨clip_pde _,hm.2⟩ (π t)))
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,t,rfl⟩ := mem_iUnion₂.mp hv
    refine le_trans ?_ (ordered_le_matched hs hf hg hw.2)
    refine ordered_lower (hB _ hw.2) (fun π _ => ⟨π.symm t,?_⟩)
    rw [π.apply_symm_apply,← dist_eq_norm, dist_comm]
    exact infDist_le_dist_of_mem (mem_image_of_mem _
      (unionArcs_mem (clip_mem_ballN n hw.2) (π.symm t)))

end FoldManifolds
