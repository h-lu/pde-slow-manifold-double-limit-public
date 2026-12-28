module
public import Solution.FixedChart.Family
public import Solution.Strip.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform proximity to the entrance at short slow times
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : FoldManifolds.E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H H₀ T : ℝ} {f g : ℝ → ℝ}
variable {S : Family} {w z : W} {m : Frame} {N E₀ P₀ D₀ U c₀ : ℝ}
variable {κ : ℕ → Critical} {raw : ℝ → ℕ → Raw} {E C₀ : ℝ}

variable {η θ ι γ : ℝ}

def BandNear (p : Data) (l : ℕ) (K b C M a τ ε : ℝ) :=
  ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
    let y := {p with r := z}
    ∀ H₀ T c δ S, PricedCharts y l K b C M H₀ a T c δ S → e ∈ Ioc 0 S.ε₀ → ∀ n,
      (S.m e n).ψ (par 0 0) = pt (flat (ai y e)) (flat y.b) →
      ∀ w ∈ ballN n z, ∀ t ≥ 0, e*t ≤ τ →
        ‖(S.m e n).ψ (par t w)-rootState y‖ < ε

theorem CrossingControl.band_near (q : CrossingControl p l K b C M A V L r H d σ c B)
    (hs : ExitRadius p r H d s) (hb : EntryBand p d η τ γ)
    (hγ : phaseLip p l b C*(r/2) ≤ γ) (hε : r/2+(η+τ) < α) (a : ℝ) :
    BandNear p l K b C M a τ α := by
  let D := min s η
  have hD : 0 < D := lt_min hs.pos hb.pos
  have h₁ : ∀ᶠ z in 𝓝[>] (0:ℝ), launchCost p l b C*z < D/2 :=
    ((show Continuous (fun z : ℝ => launchCost p l b C*z) by fun_prop).continuousAt
      (x := 0) |>.eventually (gt_mem_nhds (by simpa using half_pos hD))).filter_mono
        nhdsWithin_le_nhds
  have h₂ : ∀ᶠ e in 𝓝[>] (0:ℝ), a*e < D/2 :=
    ((show Continuous (fun e : ℝ => a*e) by fun_prop).continuousAt
      (x := 0) |>.eventually (gt_mem_nhds (by simpa using half_pos hD))).filter_mono
        nhdsWithin_le_nhds
  unfold BandNear
  filter_upwards [h₁,Ioc_mem_nhdsGT (show 0 < (α-(r/2+(η+τ)))/3 by linarith)] with z hz hz'
  filter_upwards [h₂,Ioc_mem_nhdsGT (half_pos q.positive)] with e he he' y H₀ T c' δ S h hS n ho w hw t ht ht'
  have hplan := h.recovery hS n
  have hw' : w ∈ ballN n (2*z) := ⟨hw.1,by linarith [norm_nonneg w,hw.2]⟩
  have hi := hplan.launch hw'.2 ho (h.start e hS).2.1.2.1
  rw [launchCost_resize] at hi
  have hn : 0 ≤ launchCost p l b C :=
    mul_nonneg (Real.exp_pos _).le (by
      have hh : 1 ≤ rootLip p := h.root.lip
      linarith)
  have h₀ := hi.trans_lt (show launchCost p l b C * ‖w‖ + a*e < D by
    linarith [mul_le_mul_of_nonneg_left hw.2.le hn])
  obtain ⟨hu,hv⟩ := (q.resize z).short he' (hs.resize z) (hb.resize z)
    (by rw [phaseLip_resize]; exact hγ) (hplan.lead_extended hw'.2) h₀ ht ht'
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_le_add (hplan.distance ⟨ht,hu.le⟩ hw') hv).trans_lt (by linarith [hw.2,hz'.2]))



theorem ForceJets.band_near (q : ForceJets p l K b C M)
    (h : Sections p) (hr : Admissible p.R) (hα : 0 < α) (a : ℝ) :
    ∃ τ ∈ Ioo 0 (p.b/4), BandNear p l K b C M a τ α := by
  obtain ⟨A,V,L,B,hb⟩ := h.sectionBox
  obtain ⟨r,H,d,σ,c,hq⟩ := q.crossing_control hb hr
  obtain ⟨η,τ,γ,hη,hτ,hi⟩ := hb.band hr ((le_max_left _ _).trans_lt hq.signs.size)
    hq.mean (show 0 < α/4 by positivity)
  have h₁ : ∀ᶠ s in 𝓝[>] (0:ℝ), phaseLip p l b C*(s/2) ≤ γ :=
    ((show Continuous (fun s : ℝ => phaseLip p l b C*(s/2)) by fun_prop).continuousAt
      (x := 0) |>.eventually (eventually_le_nhds (by simpa using hi.margin))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨s,hs,hs',h₂⟩ := (h₁.and (show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 (min r α) from
    Ioo_mem_nhdsGT (lt_min hq.positive hα))).exists
  obtain ⟨hu,hv⟩ := lt_min_iff.mp h₂
  have hq' := hq.shrink hs' hu.le
  obtain ⟨_,hh⟩ := hq'.radius
  exact ⟨τ,hi.time,hq'.band_near hh hi hs (by linarith) a⟩



end FoldManifolds

