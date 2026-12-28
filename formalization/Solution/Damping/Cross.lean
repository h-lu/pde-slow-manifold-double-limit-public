module
public import Solution.Damping.Passage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank-independent transverse exit along the actual uncut dynamics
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

theorem First.closed_le (h : First f τ u a) (ht : t ∈ Icc τ u) : f t ≤ a := by
  rcases ht.2.eq_or_lt with h'|h'
  · rw [h',h.2.1]
  exact (h.2.2 _ ⟨ht.1,h'⟩).le

structure PhysicalCrossing (p : Data) (n : ℕ) (e d σ c r δ : ℝ) (Y : Path) (t u : ℝ) :
    Prop extends Uncut p n e u d r δ Y where
  test : u ≤ testEnd p e
  beyond : aMean (Y u) = d
  exit : t ∈ Ioo 0 u
  first : First (aMean ∘ Y) 0 t p.ρ
  late : clock p e t < σ
  speed : ∀ s ∈ Icc 0 u, p.ρ/2 ≤ aMean (Y s) → c ≤ mode p p.R.f e (Y s) 0

structure CrossingControl (p : Data) (l : ℕ) (K b C M A V L r H d σ c : ℝ) (B : ℝ → ℝ) :
    Prop extends WaveControl p l K b C M A V L r H B where
  signs : PassageSigns p d σ c
  mean : d ≤ A
  margin : d+r < p.d
  error : phaseLip p l b C * r ≤ c
  early : 2*d*r < c*p.b/2

namespace CrossingControl
variable (q : CrossingControl p l K b C M A V L r H d σ c B)
include q

theorem shrink (hs : 0 < s) (hr : s ≤ r) :
    CrossingControl p l K b C M A V L s H d σ c B :=
  ⟨q.toWaveControl.shrink hs hr,q.signs,q.mean,by linarith [q.margin],
    (mul_le_mul_of_nonneg_left hr q.jets.phase_nn).trans q.error,
    (mul_le_mul_of_nonneg_left hr (by have := q.signs.width; positivity)).trans_lt q.early⟩

theorem crossing (he : e ∈ Ioc 0 r)
    (hY : Extended p n e 0 (horizon p e) (Y - meanPath p e))
    (h₀ : aMean (Y 0) ∈ Ioo (-d) 0)
    (hw : coupledGain H (2*p.b) * waveSize (Y 0) < r) :
    ∃ t u, PhysicalCrossing p n e d σ c r (phaseLip p l b C * r) Y t u := by
  have htest := testEnd_mem q.jets.entry he.1
  have hcont : ContinuousOn (aMean ∘ Y) (Icc 0 (testEnd p e)) :=
    aMeanCL.continuous.comp_continuousOn (hY.full_cont.mono (Icc_subset_Icc_right htest.2.le))
  have hu (u : ℝ) (hu : u ∈ Icc 0 (testEnd p e)) (ha : ∀ t ∈ Icc 0 u, |aMean (Y t)| ≤ d) :=
    q.restore he (hY.restrict le_rfl hu.1 (hu.2.trans htest.2.le)) hu.2 q.margin q.mean ha hw
  have hreach : ∃ t ∈ Icc 0 (testEnd p e), d ≤ |aMean (Y t)| := by
    by_contra! hn
    have hi := hu _ (right_mem_Icc.mpr htest.1.le) (fun t ht => (hn t ht).le)
    exact q.signs.late_contradiction he.1 hi.trace q.error
      ((mul_le_mul_of_nonneg_left he.2
        (by have := q.signs.width; positivity)).trans_lt q.early)
  obtain ⟨z,hz,hz'⟩ := hreach
  have h₀' : |aMean (Y 0)| < d := abs_lt.mpr ⟨h₀.1,h₀.2.trans q.signs.width⟩
  obtain ⟨u,ht,hf⟩ := exists_first (hcont.abs.mono (Icc_subset_Icc_right hz.2)) h₀' hz' hz.1
  have htt := ht.2.trans hz.2
  have hi := hu u ⟨ht.1.le,htt⟩ (fun _ hh => hf.closed_le hh)
  have hdu : aMean (Y u) = d := by
    have hh : -d < aMean (Y u) := q.signs.no_left he.1 hi.trace htt q.error h₀.1
      (right_mem_Icc.mpr ht.1.le)
    have hm : |aMean (Y u)| = d := hf.2.1
    rcases le_total 0 (aMean (Y u)) with h|h
    · rwa [abs_of_nonneg h] at hm
    rw [abs_of_nonpos h] at hm
    linarith
  have hρ := q.signs.sections.2.1
  obtain ⟨t,ht',hf'⟩ := exists_first hi.trace.cont (h₀.2.trans hρ) (q.signs.rho.le.trans hdu.ge) ht.1.le
  have htu : t < u := lt_of_le_of_ne ht'.2 (fun he => by
    subst t
    exact q.signs.rho.ne (hf'.2.1.symm.trans hdu))
  have hfast {s} := q.signs.fast_zone (t := s) he.1 hi.trace htt q.error h₀.2
  refine ⟨t,u,hi,htt,hdu,⟨ht'.1,htu⟩,hf',
    (hfast (Ioc_subset_Icc_self ht') (by rw [hf'.2.1]; linarith)).1,?_⟩
  intro s hs he'
  have h₁ : 2*c ≤ p.R.f (aMean (Y s),clock p e s,0) := (hfast hs he').2
  linarith [q.error,(abs_le.mp (hi.error s hs)).1]

end CrossingControl


theorem ForceJets.crossing_control (q : ForceJets p l K b C M)
    (h : SectionBox p A V L B) (hr : Admissible p.R) :
    ∃ r H d σ c, CrossingControl p l K b C M A V L r H d σ c B := by
  obtain ⟨d,σ,c,hA,hc⟩ := h.passage_signs hr
  obtain ⟨R,H,hw⟩ := q.wave_control h
  have h₁ : ∀ᶠ r in 𝓝[>] (0:ℝ), phaseLip p l b C*r ≤ c :=
    ((show Continuous (fun r : ℝ => phaseLip p l b C*r) by fun_prop).continuousAt
      (x := 0) |>.eventually (eventually_le_nhds (by simpa using hc.pos))).filter_mono
        nhdsWithin_le_nhds
  have h₂ : ∀ᶠ r in 𝓝[>] (0:ℝ), 2*d*r < c*p.b/2 :=
    ((show Continuous (fun r : ℝ => 2*d*r) by fun_prop).continuousAt (x := 0) |>.eventually
      (gt_mem_nhds (by simpa using half_pos (mul_pos hc.pos q.entry)))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨r,h₁',h₂',h₃⟩ := (h₁.and (h₂.and
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (min R (p.d - d)) from
      Ioo_mem_nhdsGT (lt_min hw.positive (sub_pos.mpr hc.scale))))).exists
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp h₃.2
  exact ⟨r,H,d,σ,c,hw.shrink h₃.1 h₄.le,hc,hA.le,by linarith,h₁',h₂'⟩


end FoldManifolds
