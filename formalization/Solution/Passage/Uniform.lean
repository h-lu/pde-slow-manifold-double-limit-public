module
public import Solution.Passage.Through
public import Solution.Scalar.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The homogeneous passage for the corrected and prescribed entrance data
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {h L A V c e η D R H : ℝ} {B : ℝ → ℝ}

theorem ScalarSections.passages (h : ScalarSections p A V B) (hr : Admissible p.R)
    (hR : max |ub p| p.ρ < R) (ha : R ≤ A) :
    ∃ C > 0, ∃ r ∈ Ioo p.ρ R, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ l ∈ Icc (-(e^2)) 0,
      ∃ y u t, PreparedPassage p e l C r R y u t := by
  obtain ⟨c,η,L,K,hc⟩ := h.control hr
  obtain ⟨D,hD,hd⟩ := h.prepared
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hR
  obtain ⟨r,hr',hr''⟩ := exists_between h₂
  have hm : ∀ᶠ e in 𝓝 (0:ℝ), |ub p| + D*e + L*e^2 < R :=
    (show ContinuousAt (fun e : ℝ => |ub p| + D*e + L*e^2) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using h₁)
  have hv : ∀ᶠ e in 𝓝 (0:ℝ), p.b + e < V :=
    (continuousAt_const.add (continuousAt_id' _)).eventually_lt
      continuousAt_const (by simpa using h.vertical)
  have hk : ∀ᶠ e in 𝓝 (0:ℝ), (K:ℝ)*(L+1)*e < baseSlope p-c :=
    (show ContinuousAt (fun e : ℝ => (K:ℝ)*(L+1)*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using sub_pos.mpr hc.slope.2)
  have hu : ∀ᶠ e in 𝓝 (0:ℝ), 2*A*e < c*p.b/2 :=
    (show ContinuousAt (fun e : ℝ => 2*A*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp only [mul_zero]; have := hc.slope.1; have := h.sections.1; positivity)
  refine ⟨max D c⁻¹,hD.trans_le (le_max_left _ _),r,⟨hr',hr''⟩,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hc.small,Ioc_mem_nhdsGT zero_lt_one,hd,
    (hm.and (hv.and (hk.and hu))).filter_mono nhdsWithin_le_nhds] with e he he' hd' hh l hl
  exact hc.through ⟨he,he'.2,hd'.1,hd'.2,hh.1,hh.2.2.1.le⟩ hl hh.2.1.le hh.2.2.2 hr' hr'' ha

theorem Sections.passages (h : Sections p) (hr : Admissible p.R)
    (hH : max |ub p| p.ρ < H) :
    ∃ R ∈ Ioo (max |ub p| p.ρ) H, ∃ C > 0, ∃ r ∈ Ioo p.ρ R,
      ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ l ∈ Icc (-(e^2)) 0, ∃ y u t, PreparedPassage p e l C r R y u t := by
  obtain ⟨A,V,B,h₁⟩ := h.scalar
  obtain ⟨R,hR,hR'⟩ := exists_between (lt_min hH h₁.upper)
  exact ⟨R,⟨hR,(lt_min_iff.mp hR').1⟩,h₁.passages hr hR (lt_min_iff.mp hR').2.le⟩

theorem Sections.homogeneous (h : Sections p) (hr : Admissible p.R)
    (hh : 1/2 < p.h) (hB : 1 ≤ p.B) :
    ∃ C > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ y u, Homogeneous p e C (past p e) u y ∧
      ∀ s ∈ Icc (past p e) u, |y s| < p.d := by
  obtain ⟨R,hR,C,hC,r,_,hs⟩ := h.passages hr h.2.2.1
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,self_mem_nhdsWithin] with e he he'
  obtain ⟨y,u,t,hp⟩ := he _ (past_short hh hB he')
  exact ⟨y,u,hp.prepared,fun s hst =>
    (hp.range s (Icc_subset_Icc_right hp.larger.1.le hst)).1.trans hR.2⟩

theorem prescribed_homogeneous {R : Reaction} (hr : Admissible R) (h : ℝ) (hL : 0 < L) :
    ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)),
      ∃ C > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ y u, ∀ r : ℝ,
        Homogeneous ⟨h,L,R,0,0,s.1,s.2,0,r⟩ e C 0 u y := by
  filter_upwards [eventual_sections hr hL zero_lt_one h 0 0 0] with s hs
  obtain ⟨_,_,C,hC,_,_,hp⟩ := hs.passages hr hs.2.2.1
  refine ⟨C,hC,?_⟩
  filter_upwards [hp] with e he
  obtain ⟨y,u,_,hy⟩ := he 0 (right_mem_Icc.mpr (neg_nonpos.mpr (sq_nonneg e)))
  exact ⟨y,u,fun _ => hy.prepared⟩


end FoldManifolds

