module
public import Solution.Prefix.Agreement
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer of ambient differentials including both endpoints of the time strip
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n : ℕ} {e l u r : ℝ} {m m' : Frame} {x : D}

def timeBox (l u r : ℝ) : Set D := {x | x.fst ∈ Icc l u ∧ ‖x.snd‖ < r}

theorem timeBox_eq (l u r : ℝ) :
    timeBox l u r = timeCL ⁻¹' Icc l u ∩ labelCL ⁻¹' ball (0:W) r := by
  ext x
  simp only [timeBox,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_ball_zero_iff]
  rfl

theorem timeBox_unique (hl : l < u) (hr : 0 < r) : UniqueDiffOn ℝ (timeBox l u r) := by
  rw [timeBox_eq]
  refine uniqueDiffOn_convex (((convex_Icc l u).linear_preimage timeCL.toLinearMap).inter
    ((convex_ball _ r).linear_preimage labelCL.toLinearMap)) ?_
  obtain ⟨t,ht,ht'⟩ := exists_between hl
  refine ⟨par t 0,mem_interior_iff_mem_nhds.mpr (inter_mem ?_ ?_)⟩
  · exact timeCL.continuous.continuousAt.preimage_mem_nhds (Icc_mem_nhds ht ht')
  · exact labelCL.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (0:W) hr)

theorem timeBox_derivative {f g : Chart} (hl : l < u) (hx : x ∈ timeBox l u r)
    (h : EqOn f g (timeBox l u r)) (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    fderiv ℝ f x = fderiv ℝ g x := by
  have hu := timeBox_unique hl ((norm_nonneg _).trans_lt hx.2) x hx
  exact hu.eq (hf.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    ((hg.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt.congr h (h hx))

theorem SamePrefixes.starter (h : SamePrefixes p n e m m') :
    EqOn (starterMap p n e m) (starterMap p n e m')
      (timeBox (past p e) (last p e) (2*p.r)) := by
  intro x hx
  exact h.start _ (low_mem (clip_mem_ballN n hx.2) _ _) (low_idem _ _ _) hx.1

theorem SamePrefixes.remainder (h : SamePrefixes p n e m m')
    (hh : 1/2 < p.h) (hb : 0 < p.b) (he : 0 < e) (j : ℕ) :
    EqOn (FoldManifolds.remainder p n e m j) (FoldManifolds.remainder p n e m' j)
      (timeBox 0 (horizon p e) (2*p.r)) := by
  intro x hx
  have hc : par x.fst (clip n x.snd) ∈ cylinder n (horizon p e) (2*p.r) :=
    ⟨hx.1,clip_mem_ballN _ hx.2⟩
  simp only [FoldManifolds.remainder,base]
  rw [h.ψ hc,h.path _ hc j (observation_mem hh hb he hc.1)]

theorem SamePrefixes.transfer_tail {A : ℝ → ℝ} {η E₀ : ℝ} (h : SamePrefixes p n e m m')
    (hh : 1/2 < p.h) (hb : 0 < p.b) (he : 0 < e) (ht : Trial p n e η A m)
    (hs : TailBounds p n e E₀ m') :
    TailBounds p n e E₀ m := by
  intro x hx j hj
  have hl : 0 < horizon p e := by unfold horizon; positivity
  have hx' : x ∈ timeBox 0 (horizon p e) (2*p.r) := ⟨hx.1,hx.2.2⟩
  have hg := h.remainder hh hb he j
  have hm := (ht.2 _ hx).2.2 j hj
  have h' := hs x hx j hj
  have hd := timeBox_derivative hl hx' hg hm h'.1
  refine ⟨hm,?_,?_⟩
  · rw [hd]; exact h'.2.1
  · rw [hd,hg hx']; exact h'.2.2


end FoldManifolds
