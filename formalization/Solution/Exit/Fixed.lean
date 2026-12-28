module
public import Solution.Exit.Implicit
public import Solution.Entry.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-label first hits, speed and regularity of the time function
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n l : ℕ} {e c t u K b C M H N E₀ δ a T : ℝ} {f : Chart}
  {m : Frame} {S : Family} {x : D} {v w : W} {τ : W → ℝ}

def chartMean (f : Chart) (w : W) (t : ℝ) := aMean (f (par t w))
def exitTime (p : Data) (f : Chart) (w : W) := hitTime (chartMean f w) p.ρ

structure FixedExit (p : Data) (e c : ℝ) (f : Chart) (w : W) (t : ℝ) : Prop where
  time : t ∈ Ioo 0 (horizon p e)
  negative : chartMean f w 0 < 0
  first : First (chartMean f w) 0 t p.ρ
  fixed : c ≤ deriv (chartMean f w) t
  physical : c ≤ mode p p.R.f e (f (par t w)) 0
  inside : ∀ s ∈ Icc 0 t, ‖(f (par s w)).fst‖ < p.d ∧ ‖Q (f (par s w)).snd‖ < p.d

def Traverses (p : Data) (n : ℕ) (e c : ℝ) (f : Chart) :=
  ∀ w ∈ ballN n p.r, ∃ t, FixedExit p e c f w t

def readMeanTime (n : ℕ) (f : Chart) (y : W × ℝ) := chartMean f (clip n y.1) y.2

theorem readMeanTime_smooth
    (hh : ContDiffAt ℝ 1 (lift n f) (par t w)) :
    ContDiffAt ℝ 1 (readMeanTime n f) (w,t) := by
  have he : readMeanTime n f =
      aMeanCL ∘ lift n f ∘ (fun y : W × ℝ => parTime y.2 + parLabel y.1) := by
    ext1 y
    simp only [Function.comp_apply,parTime_apply,parLabel_apply,par_add,add_zero,zero_add]
    change _ = aMean (lift n f (par y.2 y.1))
    simp [readMeanTime,chartMean,aMean,lift,base]
  rw [he]
  have hd : ContDiffAt ℝ 1 (fun y : W × ℝ => parTime y.2 + parLabel y.1) (w,t) :=
    (parTime.contDiff.contDiffAt.comp _ contDiffAt_snd).add
      (parLabel.contDiff.contDiffAt.comp _ contDiffAt_fst)
  have hi : parTime t + parLabel w = par t w := by simp [par_add]
  rw [← hi] at hh
  exact aMeanCL.contDiff.contDiffAt.comp _ (hh.comp (w,t) (f := fun y : W × ℝ => parTime y.2 + parLabel y.1) hd)

theorem FixedExit.regular (h : FixedExit p e c f w t) (hc : 0 < c) (hw : clip n w = w)
    (hd : ContDiffAt ℝ 1 (base n f) (par t w)) :
    Speeds p n e c f (par t w) := by
  refine ⟨?_,h.fixed,h.physical⟩
  have hf := (aMeanCL.contDiff.contDiffAt.comp _ hd).differentiableAt one_ne_zero
  have he := (hf.hasFDerivAt.comp_hasDerivAt t (par_hasDerivAt t w)).deriv
  have hu : (⇑aMeanCL ∘ base n f) ∘ (fun s => par s w) = chartMean f w := by
    ext1 s
    simp only [Function.comp_apply,base,par_snd,par_fst,hw]
    rfl
  rw [hu] at he
  let b := deriv (chartMean f w) t
  have hb : b ≠ 0 := (hc.trans_le h.fixed).ne'
  refine ⟨b⁻¹ • par 1 0,by simp,?_⟩
  change fderiv ℝ (⇑aMeanCL ∘ base n f) (par t w) (b⁻¹ • par 1 0) = _
  rw [map_smul,smul_eq_mul,← he]
  exact inv_mul_cancel₀ hb

theorem FixedExit.duration_smooth (h : FixedExit p e c f w t) (hc : 0 < c)
    (hw : w ∈ ballN n p.r)
    (hs : ∀ x ∈ strip (horizon p e) p.r, ContDiffAt ℝ 1 (lift n f) x) :
    ContDiffAt ℝ 1 (duration n (exitTime p f)) w := by
  have hf (s : ℝ) (hh : s ∈ Icc 0 (horizon p e)) := readMeanTime_smooth (w := w) (t := s)
    (hs (par s w) ⟨hh,hw.2⟩)
  have ht := Ioo_subset_Icc_self h.time
  have he : (fun s => readMeanTime n f (w,s)) = chartMean f w := by
    ext1 s; simp [readMeanTime,hw.1]
  have hh : First (fun s => readMeanTime n f (w,s)) 0 t p.ρ := he.symm ▸ h.first
  refine hh.smooth_time h.time
    (fun s hst => (hf _ (Icc_subset_Icc_right ht.2 hst)).continuousAt) ?_ (hf _ ht)
    (by rw [he]; exact (hc.trans_le h.fixed).ne')
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw.2)] with v hv s hs'
  exact ((readMeanTime_smooth (hs (par s v) ⟨hs',hv⟩)).continuousAt.comp (f := fun t => (v,t))
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

theorem Traverses.at_exit (h : Traverses p n e c f) (hw : w ∈ ballN n p.r) :
    FixedExit p e c f w (exitTime p f w) := by
  obtain ⟨t,ht⟩ := h w hw
  rw [exitTime,ht.first.hit_eq]
  exact ht


end FoldManifolds
