module
public import Solution.Dynamics.Prefixes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passage from the local tube obstruction to nonexistence of an invariant set
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {k : Critical} {e t : ℝ} {S : Family} {M₀ : Set E}

theorem atBase_continuous (p : Data) : Continuous (atBase p) :=
  continuous_const.add extLI.continuous

theorem translated_continuousAt (h : ContDiffAt ℝ 1 (U k) (atBase p 0)) (e : ℝ) :
    ContinuousAt (translated p k e) 0 := by
  have hu := (h.continuousAt.comp (atBase_continuous p).continuousAt).add
    (continuousAt_const (y := flat (ai p e - ub p)))
  have hh := (ptFast.continuous.continuousAt.comp hu).add
    (ptSlow.continuous.continuousAt.comp (atBase_continuous p).continuousAt)
  simpa only [Function.comp_def, ptFast_apply,ptSlow_apply, Pi.add_def, pt_add,
    add_zero,zero_add] using! hh

theorem Core.entrance_diff (h : Core p S) (hr : 0 < p.r) :
    ContDiffAt ℝ 1 (U (S.crit pde)) (atBase p 0) := by
  obtain ⟨_,_,_,_,_,d,hd⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he⟩ := (hd pde).1
  exact (he 0 (zero_mem_ballN _ (by linarith))).2.2

theorem EntranceGerm.contains (h : EntranceGerm p k e M₀)
    (hr : 0 < p.r) (hu : ContDiffAt ℝ 1 (U k) (atBase p 0)) :
    ∃ r ∈ Ioc 0 p.r, MapsTo (translated p k e) (ballN pde r) M₀ := by
  obtain ⟨_,_,_,_,O,_,_,_,ho,hy,_,_,_,_,he⟩ := h
  obtain ⟨r,hr',hrO⟩ := Metric.mem_nhds_iff.mp
    ((translated_continuousAt hu e) (ho.mem_nhds hy))
  refine ⟨min r p.r,⟨lt_min hr' hr,min_le_right _ _⟩,?_⟩
  intro w hw
  have hb : w ∈ ball (0:W) r := mem_ball_zero_iff.mpr (lt_min_iff.mp hw.2).1
  have hv : bMean (translated p k e w) = p.b := vOf_zero_apply _ _
  exact (he _ (hrO hb) hv).2.mpr ⟨w,⟨hw.1,(lt_min_iff.mp hw.2).2⟩,rfl⟩

theorem NoLocalTube.obstruction (h : NoLocalTube p S e) (hc : Core p S)
    (hr : 0 < p.r) (hp : RawPassage p S e pde) (hnu : RawNonuniform p S e) :
    Obstruction p S e := by
  rintro ⟨V,hi,_,hg⟩
  obtain ⟨r,hr',hrV⟩ := hg.contains hr (hc.entrance_diff hr)
  have h₀ := (hp.2.2.2.1 _ (zero_mem_ballN pde hr)).2.1
  rw [hp.2.1] at h₀
  obtain ⟨r',hr'',ht,_⟩ := hnu.1 (S.endA e/2) ⟨half_pos h₀,half_lt_self h₀⟩ r hr'.1
  refine h ⟨V,hg,r',⟨hr''.1,hr''.2.trans (min_le_right _ _)⟩,_,half_pos h₀,?_⟩
  intro w hw
  have hwt := ht pde w hw.2
  rw [clip_pde] at hwt
  have hwr := hw.2.trans_le (hr''.2.trans (min_le_left _ _))
  obtain ⟨he,_,hs,_⟩ := hp.2.2.2.1 w ⟨hw.1,hwr.trans_le hr'.2⟩
  have hin := hi.stays hs (he.symm ▸ hrV (show w ∈ ballN pde r from ⟨hw.1,hwr⟩))
  exact ⟨hwt,fun s hst => hin (Icc_subset_Icc_right hwt.le hst)⟩


end FoldManifolds
