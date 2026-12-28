module
public import Solution.BandLimits.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint obstruction for every positive limit at or below threshold
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {u₀ u₁ : W} {σ χ γ r₀ r₁ : ℝ}
variable {D₇ D₈ ε₀ : ℝ} {ε : ℕ → ℝ} {ν₀ : ℕ → ℕ}

variable {i : Test} {S' : Family} {C₀ : ℝ}


theorem BandObstruction.boundary (h : BandObstruction p S) (hπ : p.L = Real.pi)
    (hB : 0 < p.B) (hρ : 0 < p.ρ) (hs : Realizes p C C₀ S) (hj : Joint ε ν₀)
    (hc : 0 < c) (ht : Tendsto (ratio p ε ν₀) atTop (𝓝 c)) (hb : (2*p.h+2)*c ≤ p.b)
    (hR : R ∈ Ioc 0 (p.r/4)) :
    Tendsto (fun j => FoldManifolds.Z S .gap (ε j) (ν₀ j) p.ρ R) atTop (𝓝 1) ∧
      Above (fun j => FoldManifolds.Z S .relative (ε j) (ν₀ j) p.ρ R) 0 := by
  obtain ⟨h₀,S',rfl,hw⟩ := h
  obtain ⟨η,hη,hi⟩ := hw R hR _ (half_pos hc)
  have ha := (hj.2.1.eventually hi).and (hj.rank_band hπ hB hc ht hb hη)
  have he := hj.small hs.positive
  have hv : Tendsto ε atTop (𝓝 0) := hj.2.1.mono_right nhdsWithin_le_nhds
  constructor
  · have hu : Tendsto (fun j => 1-7*ε j) atTop (𝓝 1) := by
      simpa using (hv.const_mul 7).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds ?_ ?_
    · filter_upwards [he,ha] with j he' hh
      exact ((hh.1 _ hh.2).terminal hs.scores he' hρ hR.2).1
    filter_upwards [he] with j he'
    exact hs.scores.worst_gap_le he' (right_mem_Icc.mpr hρ.le) (closedBall_subset_closedBall hR.2)
  refine ⟨tiltLower p/4,by positivity,?_⟩
  filter_upwards [he,ha,hv.eventually (ge_mem_nhds (show 0 < tiltLower p/24 by positivity))]
    with j he' hh hx
  linarith only [((hh.1 _ hh.2).terminal hs.scores he' hρ hR.2).2,hx]

end FoldManifolds
