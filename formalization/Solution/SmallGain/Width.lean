module
public import Solution.SmallGain.Exponent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous smallness of the inverse scale and weighted terminal data
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D' P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}
variable {P₁ P₂ : Col} {v₄ v₅ : D} {x₂ x₃ x₄ : E}


theorem gain_costs (g : ForceJets p d₀ K b C M) (hB : 1 ≤ p.B)
    (hπ : p.L = Real.pi) (hb : 0 < p.b) (hD : 0 < D₁) (D₂ : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ {n u c φ κ₀ P₁ δ N},
      HeatBasis p n e (Real.exp (D₂/e)) φ κ₀ u c P₁ → Split P₁ →
      ColumnData p d₀ K b C M δ N e φ → EntranceData p n κ₀ →
      0 < n → ‖c‖ < 2*p.r → u ∈ stepInterval p e → p.b+D₁ ≤ e*u →
      leastSize P₁ ≤ expM p e (-(p.b+D₁/2)) ∧
      unitPrice e (Real.exp (D₂/e)) * leastSize P₁ ≤ 1/2 ∧
      Real.exp (bulkRate p e*(u-past p e))*(unitPrice e (Real.exp (D₂/e))*leastSize P₁) ≤
        grain p e := by
  obtain ⟨r,hr,hf⟩ := excess_fraction hb hD
  have hi := Moderate.unit_price hB (Moderate.exp hB D₂)
  have hj := ((hi.mul (Moderate.grain_inv hB)).mul (Moderate.const hB 2))
  have hσ : 0 < D₁/8 := by positivity
  filter_upwards [least_gain g hπ hB hr,(Moderate.const hB (rootLip p+1)).below hπ hB hσ,
    hj.reserve hB hπ hσ] with e he hu hv n u c φ κ₀ P₁ δ N h hP hd hg hn hc ht ha
  let x := e*(u-past p e)
  have hx : p.b+D₁ ≤ x := ha.trans (mul_le_mul_of_nonneg_left
    (show u ≤ u-past p e by linarith [(past_bounds p g.order e).2]) h.ep.1.le)
  have h₁ : leastSize P₁ ≤ expM p e (-((1-5*r)*x-D₁/8)) := by
    refine (he h hP hd hg hn hc ht).trans ((mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans hu) (expM_pos _ _ _).le).trans_eq ?_)
    rw [expM_mul]
    unfold x
    congr 1
    ring
  have hh := (expM_mono p e (neg_le_neg (hf _ hx).1))
  have h₂ := hv (hf _ hx).2 h₁ hP.least_pos.le
  let L := unitPrice e (Real.exp (D₂/e)) * leastSize P₁
  have h₃ : Real.exp (bulkRate p e*(u-past p e)) * L ≤ grain p e/2 := by
    rw [bulk_exp]
    have hf' : expM p e (x/4)*expM p e (-(x/4)) = 1 := by
      rw [expM_mul,add_neg_cancel,expM_zero]
    have h₄ := (mul_le_mul_of_nonneg_left h₂ (expM_pos p e (x/4)).le).trans_eq hf'
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← div_le_one (grain_pos p e),div_eq_mul_inv]
    change expM p e (x/4)*L*2*_ ≤ _
    unfold L
    exact le_trans (le_of_eq (by ring)) h₄
  have h₅ : 1 ≤ Real.exp (bulkRate p e*(u-past p e)) := Real.one_le_exp_iff.mpr
    (mul_nonneg (div_nonneg (mul_nonneg h.ep.1.le (μ_nonneg p _)) (by norm_num))
      (sub_nonneg.mpr ht.1))
  have h₆ := grain_le (by linarith [g.order] : 0 ≤ p.h) e
  have h₇ := grain_pos p e
  exact ⟨h₁.trans hh,(le_mul_of_one_le_left (mul_pos h.price_pos hP.least_pos).le h₅).trans
    (h₃.trans (by linarith)),h₃.trans (by linarith)⟩

end FoldManifolds
