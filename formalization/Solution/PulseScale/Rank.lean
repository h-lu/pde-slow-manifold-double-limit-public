module
public import Solution.PulseScale.Energy
public import Solution.RankMargin.Powers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite order of regularity suffices for every rank in a positive band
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


theorem RankBand.high_order (h : RankBand p δ η e n) (hd : 5*p.b ≤ (d:ℝ)*δ) :
    1/(n:ℝ)^d ≤ expM p e (-(5*p.b)) := by
  have hlog : 5*p.b*FoldManifolds.M p e ≤ (d:ℝ)*Real.log (n:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hd (μ_nonneg p (J p e-1))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h.2.1 (Nat.cast_nonneg _)
  have hi := neg_power_of_log h.1 hlog
  rwa [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_natCast,← one_div] at hi

theorem band_size (hπ : p.L = Real.pi) (hB : 1 ≤ p.B) (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ {η n}, RankBand p δ η e n → 2*J p e ≤ n := by
  have hb := zero_lt_one.trans_le hB
  filter_upwards [(J_div_M hπ hb).eventually (ge_mem_nhds (half_pos hδ)),
    (M_tendsto hπ hb).eventually (eventually_gt_atTop 0)] with e hj hm η n hn
  have hi : (2:ℝ)*(J p e:ℝ) ≤ n := by
    linarith only [(div_le_iff₀ hm).mp hj,hn.2.1,Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hn.1)]
  exact_mod_cast hi

theorem band_ready (hπ : p.L = Real.pi) (hB : 1 ≤ p.B) (hb : 0 < p.b)
    (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ {η n a}, RankBand p δ η e n → SlowBox p e a → 0 < a →
      BandReady p n e a := by
  filter_upwards [band_size hπ hB hδ,(J_real_limit (zero_lt_one.trans_le hB)).eventually
    (eventually_ge_atTop (2/(3*p.b)))] with e hj hw η n a hn hs ha
  have hi := hj hn
  have ht : 2/(3*p.b) ≤ (n:ℝ) := hw.trans (Nat.cast_le.mpr (by omega))
  have he := hs.he.1
  refine ⟨hs,hπ,ha,hi,?_⟩
  rw [last,mul_comm e,mul_assoc,← mul_div_assoc,mul_div_cancel_left₀ _ he.ne']
  exact (div_le_iff₀ (by positivity)).mp (ht.trans (le_self_pow₀ (Nat.one_le_cast.mpr hn.1)
    (by decide : (2:ℕ) ≠ 0)))

end FoldManifolds
