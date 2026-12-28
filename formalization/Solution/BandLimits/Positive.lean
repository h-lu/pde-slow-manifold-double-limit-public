module
public import Solution.PulseWitness.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform inclusion in the band along a positive ratio limit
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


theorem Joint.rank_band (h : Joint ε ν₀) (hπ : p.L = Real.pi) (hB : 0 < p.B)
    (hc : 0 < c) (ht : Tendsto (ratio p ε ν₀) atTop (𝓝 c)) (hb : (2*p.h+2)*c ≤ p.b)
    (hη : 0 < η) :
    ∀ᶠ j in atTop, RankBand p (c/2) η (ε j) (ν₀ j) := by
  have h₀ := ht.eventually (le_mem_nhds (half_lt_self hc))
  have h₁ := (ht.const_mul (2*p.h+2)).eventually
    (ge_mem_nhds (hb.trans_lt (lt_add_of_pos_right _ hη)))
  filter_upwards [h₀,h₁,((M_tendsto hπ hB).comp h.2.1).eventually (eventually_gt_atTop 0)] with
    j hl hu hm
  have hM : 0 < FoldManifolds.M p (ε j) := hm
  refine ⟨(h.1 j).2,(le_div_iff₀ hM).mp hl,(div_le_iff₀ hM).mp ?_⟩
  rw [mul_div_assoc]
  exact hu

theorem hitDerivative_eq (h : clip n w₀ = clip n w₁) (S : Family) (e α : ℝ) :
    hitDerivative S e n w₀ α = hitDerivative S e n w₁ α := by
  rw [hitDerivative,hitDerivative,columns,columns,current,current,entryCoord,entryCoord,h]

end FoldManifolds
