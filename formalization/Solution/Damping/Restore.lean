module
public import Solution.Damping.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuation in the original equations up to a prescribed mean boundary
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T h : ℝ} {f g : ℝ → ℝ}

theorem Extended.full_cont (hY : Extended p n e τ u (Y - meanPath p e)) :
    ContinuousOn Y (Icc τ u) := by
  simpa only [sub_add_cancel] using hY.continuous.add (meanPath_continuous p e).continuousOn

theorem Extended.full_clock (hY : Extended p n e τ u (Y - meanPath p e)) (ht : t ∈ Icc τ u) :
    bMean (Y t) = clock p e t := by
  have hi := (hY.fluc ht).2
  change ((Y t).snd - flat (clock p e t)) 0 = 0 at hi
  simpa [bMean,sub_eq_zero] using hi

structure ScalarTrace (p : Data) (e u d δ : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 u)
  size : ∀ t ∈ Icc 0 u, |f t| ≤ d
  ode : ∀ t ∈ Ioo 0 u, ∃ v, HasDerivAt f v t ∧ |v - p.R.f (f t,clock p e t,0)| ≤ δ

structure Uncut (p : Data) (n : ℕ) (e u d r δ : ℝ) (Y : Path) : Prop where
  trace : ScalarTrace p e u d δ (aMean ∘ Y)
  wave : ∀ t ∈ Icc 0 u, waveSize (Y t) < r
  inside : ∀ t ∈ Icc 0 u, ‖(Y t).fst‖ < p.d ∧ ‖Q (Y t).snd‖ < p.d
  full : Mild p n e 0 u Y
  clock_eq : ∀ t ∈ Icc 0 u, bMean (Y t) = clock p e t
  error : ∀ t ∈ Icc 0 u,
    |mode p p.R.f e (Y t) 0 - p.R.f (aMean (Y t),clock p e t,0)| ≤ δ

theorem wave_inside (ha : |aMean x| ≤ d) (hw : waveSize x ≤ r) (hd : d+r < p.d) :
    ‖x.fst‖ < p.d ∧ ‖Q x.snd‖ < p.d :=
  ⟨(split_norm x.fst).trans_lt ((add_le_add ha ((wave_fast x).trans hw)).trans_lt hd),
    ((wave_slow x).trans hw).trans_lt
      ((le_add_of_nonneg_left ((abs_nonneg _).trans ha)).trans_lt hd)⟩

namespace WaveControl
variable (q : WaveControl p l K b C M A V L r c B)
include q

theorem restore (he : e ∈ Ioc 0 r) (hY : Extended p n e 0 u (Y - meanPath p e))
    (hu : u ≤ testEnd p e) (hd : d+r < p.d) (hd' : d ≤ A)
    (ha : ∀ t ∈ Icc 0 u, |aMean (Y t)| ≤ d)
    (hw : coupledGain c (2*p.b) * waveSize (Y 0) < r) :
    Uncut p n e u d r (phaseLip p l b C * r) Y := by
  have hv (t) (ht : t ∈ Icc 0 u) : |bMean (Y t)| ≤ p.b := by
    rw [hY.full_clock ht]
    exact clock_on_test q.jets.entry he.1 (Icc_subset_Icc_right hu ht)
  have hm (t) (ht : t ∈ Icc 0 u) : InMeans p A V (Y t) :=
    ⟨(ha _ ht).trans hd',(ha _ ht).trans (by linarith [q.positive]),
      (hv _ ht).trans q.test.vertical.le,(hv _ ht).trans (by linarith [q.jets.entry])⟩
  have hw' (t) (ht : t ∈ Icc 0 u) : waveSize (Y t) < r := by
    have hi := (le_mul_of_one_le_left (waveSize_nn (Y 0)) (q.gain_one
      (show 0 ≤ 2*p.b by linarith [q.jets.entry]))).trans_lt hw
    by_contra! hbad
    obtain ⟨z,hz,hf⟩ := exists_first
      ((waveSize_cont.comp_continuousOn hY.full_cont).mono (Icc_subset_Icc_right ht.2))
      hi hbad ht.1
    have hzu := hz.2.trans ht.2
    have hwz (s) (hs : s ∈ Icc 0 z) : waveSize (Y s) ≤ r := by
      rcases hs.2.eq_or_lt with h|h
      · exact h ▸ hf.2.1.le
      · exact (hf.2.2 s ⟨hs.1,h⟩).le
    have hzY := (hY.restrict le_rfl hz.1.le hzu).restore q.jets.cutoff q.jets.scale
      (fun s hs => by
        have hh := wave_inside (ha s (Icc_subset_Icc_right hzu hs)) (hwz _ hs) hd
        exact ⟨hh.1.le,hh.2.le⟩)
    have hzg := q.growth he hzY (fun _ hs => hm _ (Icc_subset_Icc_right hzu hs)) hwz
      (right_mem_Icc.mpr hz.1.le) (H := 2*p.b)
      (by rw [sub_zero,mul_comm]; exact (le_div_iff₀ he.1).mp (hzu.trans hu))
    exact (hzg.trans_lt hw).ne hf.2.1
  have hy t ht := wave_inside (ha t ht) (hw' t ht).le hd
  have hfull := hY.restore q.jets.cutoff q.jets.scale (fun t ht => ⟨(hy t ht).1.le,(hy t ht).2.le⟩)
  have herr (t) (ht : t ∈ Icc 0 u) :
      |mode p p.R.f e (Y t) 0 - p.R.f (aMean (Y t),clock p e t,0)| ≤ phaseLip p l b C * r := by
    rw [← hY.full_clock ht]
    obtain ⟨_,_,hs⟩ := hfull
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hm t ht
    exact q.mean_error ⟨h₁,h₃,(hw' t ht).le,(abs_of_pos he.1).trans_le he.2⟩ h₂ h₄ (hs t ht).1
  exact ⟨⟨aMeanCL.continuous.comp_continuousOn hY.full_cont,ha,fun t ht =>
    ⟨_,hfull.aMean_derivative ht,herr t (Ioo_subset_Icc_self ht)⟩⟩,
    hw',hy,hfull,fun _ ht => hY.full_clock ht,herr⟩

end WaveControl

end FoldManifolds

