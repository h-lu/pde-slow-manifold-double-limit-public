module
public import Solution.SmallerRank.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resolution fails for either test when the rank ratio tends to zero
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


theorem BandObstruction.unresolved_zero (h : BandObstruction p S)
    (hπ : p.L = Real.pi) (hB : 0 < p.B) (hh : 1/2 < p.h) (hb : 0 < p.b)
    (hρ : 0 < p.ρ) (hs : Realizes p C C₀ S) (hj : Joint ε ν₀)
    (ht : Tendsto (ratio p ε ν₀) atTop (𝓝 0)) (hR : R ∈ Ioc 0 (p.r/4)) (i : Test) :
    ¬Resolves p S i ε ν₀ R := by
  obtain ⟨h₀,S',rfl,hw⟩ := h
  intro hr
  have h₁ : 0 < 2*p.h+2 := by linarith
  let γ := p.b/(2*p.h+2)/2
  have hγ := half_pos (div_pos hb h₁)
  have h₂ : (2*p.h+2)*(2*γ) ≤ p.b := by
    rw [show 2*γ = p.b/(2*p.h+2) from mul_div_cancel₀ _ two_ne_zero,mul_div_cancel₀ _ h₁.ne']
  obtain ⟨η,hη,hi⟩ := hw _ hR _ hγ
  have hc := covering_rank hπ hB hh hγ h₂ hη
  have hv : Tendsto ε atTop (𝓝 0) := hj.2.1.mono_right nhdsWithin_le_nhds
  have hz := hr.level hj hs.positive hs.scores hR.2 le_rfl (right_mem_Icc.mpr hρ.le)
  have hu := (hz.const_mul 8).add (hv.const_mul 12)
  rw [mul_zero,mul_zero,zero_add] at hu
  apply (not_le.mpr (lt_min zero_lt_one h₀))
  apply ge_of_tendsto hu
  filter_upwards [hj.small hs.positive,hj.2.1.eventually hi,hj.2.1.eventually hc,
    ht.eventually (ge_mem_nhds hγ),((M_tendsto hπ hB).comp hj.2.1).eventually
      (eventually_gt_atTop 0)] with j he hf hc' hl hm
  obtain ⟨n,hn,hb'⟩ := hc' _ (hj.1 j).2 ((div_le_iff₀
    (show 0 < FoldManifolds.M p (ε j) from hm)).mp hl)
  exact (hf _ hb').smaller hs.scores he hρ hR.2 (hj.1 j).2 hn i

end FoldManifolds
