module
public import Solution.Damping.Source
public import Solution.Exit.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank independent estimates on the fluctuation interval
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}

def InMeans (p : Data) (A V : ℝ) (y : E) :=
  |aMean y| ≤ A ∧ |aMean y| ≤ p.d ∧ |bMean y| ≤ V ∧ |bMean y| ≤ 2*p.b

theorem WaveBox.shrink (q : WaveBox p l K b C M A V L r B) (hs : 0 < s) (hr : s ≤ r) :
    WaveBox p l K b C M A V L s B :=
  ⟨q.jets,q.test,hs,hr.trans q.scale,hr.trans q.entry,
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr
      (add_nonneg (partialCost_nn _ _ _ _) q.jets.budget.scalar.1.1))).trans q.fast⟩

structure WaveControl (p : Data) (l : ℕ) (K b C M A V L r c : ℝ) (B : ℝ → ℝ) : Prop extends
    WaveBox p l K b C M A V L r B where
  coupled : CoupledScale (μ p 1) (phaseLip p l b C) c

variable {c H : ℝ}

theorem ForceJets.wave_control (h : ForceJets p l K b C M) (hs : SectionBox p A V L B) :
    ∃ r c, WaveControl p l K b C M A V L r c B := by
  obtain ⟨r,h₀⟩ := h.wave_box hs
  obtain ⟨c,h₁⟩ := coupledScale (μ_pos p h.length (show 0 < 1 by decide)) h.phase_nn
  exact ⟨r,c,h₀,h₁⟩

namespace WaveControl
variable (q : WaveControl p l K b C M A V L r c B)
include q

theorem growth (he : e ∈ Ioc 0 r) (hY : Mild p n e τ u Y)
    (hm : ∀ s ∈ Icc τ u, InMeans p A V (Y s))
    (hw : ∀ s ∈ Icc τ u, waveSize (Y s) ≤ r)
    (ht : t ∈ Icc τ u) (hT : e*(t-τ) ≤ H) :
    waveSize (Y t) ≤ coupledGain c H * waveSize (Y τ) := by
  obtain ⟨F,hF,hs⟩ := hY
  have hi (s) (hh : s ∈ Icc τ u) : WaveRegion p A V r e (Y s) :=
    ⟨(hm s hh).1,(hm s hh).2.2.1,hw s hh,(abs_of_pos he.1).trans_le he.2⟩
  have hf (s) (hh : s ∈ Icc τ u) := q.fast_bound (hi s hh)
    (hm s hh).2.1 (hm s hh).2.2.2 (hs s hh)
  have hg (s) (hh : s ∈ Icc τ u) := q.slow_bound (hi s hh)
    (hm s hh).2.1 (hm s hh).2.2.2 (hs s hh) he.1.le
  have ha := q.coupled.gain he.1 (D := 0) le_rfl
    hF.fast_heat.fluctuation hF.slow_heat.fluctuation
    (fun j => by split
                 · exact le_rfl
                 · next hj => exact μ_mono p (Nat.one_le_iff_ne_zero.mpr hj))
    (fun j => by split <;> exact mul_nonneg he.1.le (μ_nonneg _ _))
    (fun s hh => by rw [add_zero]; exact hf s hh)
    (fun s hh => by rw [add_zero]; exact hg s hh) ht hT
  rw [add_zero] at ha
  exact ha

theorem shrink (hs : 0 < s) (hr : s ≤ r) : WaveControl p l K b C M A V L s c B :=
  ⟨q.toWaveBox.shrink hs hr,q.coupled⟩

theorem gain_one (hH : 0 ≤ H) : 1 ≤ coupledGain c H := by
  have hi : 1 ≤ 8*c := by linarith [q.coupled.unit]
  exact one_le_mul_of_one_le_of_one_le hi
    (Real.one_le_exp_iff.mpr (mul_nonneg q.coupled.drift_pos.le hH))

end WaveControl

theorem Mild.aMean_derivative (h : Mild p n e τ u Y) (ht : t ∈ Ioo τ u) :
    HasDerivAt (aMean ∘ Y) (mode p p.R.f e (Y t) 0) t := by
  obtain ⟨F,hF,hs⟩ := h
  have ha := (hF.ode ht 0).1
  rw [μ_zero,neg_zero,zero_mul,zero_add,((hs _ (Ioo_subset_Icc_self ht)).2 0).1,
    force,ite_eq_left (show keeps n 0 from by unfold keeps pde; omega)] at ha
  exact ha


end FoldManifolds

