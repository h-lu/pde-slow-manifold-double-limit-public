module
public import Solution.Attraction.Times
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common constants for attraction, crossing and adjustment at every rank
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T : ℝ} {f g : ℝ → ℝ}
variable {D₀ D₁ N η γ β₀ R₀ : ℝ}
variable {w z : W} {X₀ : X} {S : Family} {m : Frame} {ι θ T₀ : ℝ}

structure TrackPlan (p : Data) (l : ℕ) (K b C M H : ℝ) where
  A : ℝ
  V : ℝ
  L : ℝ
  B : ℝ → ℝ
  a : ℝ
  δ : ℝ
  N : ℝ
  d : ℝ
  σ : ℝ
  c : ℝ
  r : ℝ
  D₀ : ℝ
  R : ℝ
  γ : ℝ
  adjust : Adjustment p l K b C M a L H γ R
  band : AttractionBand p d σ c a L δ N
  crossing : CrossingControl p l K b C M A V L r D₀ d σ c B
  cost : 3*forceLip p l b C*σ < a*p.b/8
  error : phaseLip p l b C * r ≤ δ/8
  wave : r ≤ R
  margin : d+3*R ≤ p.d

theorem ForceJets.track_plan (h : ForceJets p l K b C M) (hs : Sections p)
    (hr : Admissible p.R) (hp : 0 < p.r) (hH : 0 < H) :
    Nonempty (TrackPlan p l K b C M H) := by
  obtain ⟨A,V,L,B,hb⟩ := hs.sectionBox
  obtain ⟨d,σ,c,a,δ,N,hd,hcost,hq⟩ := hb.bands hr h.lip_nonneg
  obtain ⟨γ,R₀,ha⟩ := h.adjustment hq.stable hq.shift hp hH
  let R := min R₀ ((p.d-d)/3)
  have hR : 0 < R := lt_min ha.radius (by linarith [hq.scale])
  have hR' : R ≤ R₀ := min_le_left _ _
  have hm : d+3*R ≤ p.d := by linarith [show R ≤ (p.d-d)/3 from min_le_right _ _]
  have ha' : Adjustment p l K b C M a L H γ R :=
    ⟨h,ha.scale,ha.shift,ha.weight,hR,hR'.trans ha.graph,ha.slope,ha.load,
      (mul_le_mul_of_nonneg_left (by linarith) (partialCost_nn _ _ _ _)).trans ha.margin⟩
  obtain ⟨r₀,D₀,hw⟩ := h.wave_control hb
  have hi : 0 < min c (δ/8) := lt_min hq.pos (by linarith [hq.radius])
  have h₁ : ∀ᶠ r in 𝓝[>] (0:ℝ), phaseLip p l b C*r ≤ min c (δ/8) :=
    ((show Continuous (fun r : ℝ => phaseLip p l b C*r) by fun_prop).continuousAt
      (x := 0) |>.eventually (eventually_le_nhds (by simpa using hi))).filter_mono
        nhdsWithin_le_nhds
  have h₂ : ∀ᶠ r in 𝓝[>] (0:ℝ), 2*d*r < c*p.b/2 :=
    ((show Continuous (fun r : ℝ => 2*d*r) by fun_prop).continuousAt (x := 0) |>.eventually
      (gt_mem_nhds (by simpa using half_pos (mul_pos hq.pos h.entry)))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨r,h₁',h₂',h₃⟩ := (h₁.and (h₂.and
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (min r₀ R) from
      Ioo_mem_nhdsGT (lt_min hw.positive hR)))).exists
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp h₃.2
  obtain ⟨h₆,h₇⟩ := le_min_iff.mp h₁'
  exact ⟨A,V,L,B,a,δ,N,d,σ,c,r,D₀,R,γ,ha',hq,
    ⟨hw.shrink h₃.1 h₄.le,hq.toPassageSigns,hd.le,by linarith,h₆,h₂'⟩,hcost,h₇,h₅.le,hm⟩

namespace TrackPlan
variable (q : TrackPlan p l K b C M H)
def startRadius (s : ℝ) := ExitRadius p q.r q.D₀ q.d s ∧
  ∀ x : E, ‖x-rootState p‖ ≤ s → |p.R.f (aMean x,p.b,0)| < q.δ/2

def Small (e : ℝ) := e ∈ Ioc 0 q.r ∧ e ≤ p.b/2 ∧ e*q.N ≤ q.a*q.δ ∧ 2*q.d*e < q.c*q.σ ∧
  ∃ α, AdjustmentStep p l K b C M q.a q.L H q.γ q.R e α

theorem small : ∀ᶠ e in 𝓝[>] (0:ℝ), q.Small e := by
  have h₁ : ∀ᶠ e in 𝓝[>] (0:ℝ), e*q.N ≤ q.a*q.δ :=
    ((show Continuous (fun e : ℝ => e*q.N) by fun_prop).continuousAt
      (x := 0) |>.eventually (eventually_le_nhds (by simpa using mul_pos q.band.stable q.band.radius))).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ e in 𝓝[>] (0:ℝ), 2*q.d*e < q.c*q.σ :=
    ((show Continuous (fun e : ℝ => 2*q.d*e) by fun_prop).continuousAt (x := 0) |>.eventually
      (gt_mem_nhds (by simpa using mul_pos q.band.pos q.band.small.1))).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [Ioc_mem_nhdsGT q.crossing.positive,Ioc_mem_nhdsGT (half_pos q.adjust.force.entry),
    h₁,h₂,q.adjust.steps] with e he hh h₃ h₄ h₅ using ⟨he,hh.2,h₃,h₄,h₅⟩

end TrackPlan

end FoldManifolds
