module
public import Solution.LeastGain.Variations
public import Solution.LeastGain.Rates
public import Solution.LeastGain.Dimension
public import Solution.RankMargin.Growth
public import Solution.Rotation.Functional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# At least one column direction has almost the maximal heat decay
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

variable {r₀ l₀ H₀ H₁ a₀ b₀ : ℝ} {i I J' : ℕ}

theorem HeatBasis.least (h : HeatBasis p n e E₀ A κ t u P) (hP : Split P)
    (hd : ColumnData p l K b C M δ N e A) (hg : EntranceData p n κ)
    (hn : 0 < n) (hu : ‖u‖ < 2*p.r) (ht : t ∈ stepInterval p e)
    (hh : a+1+(forceLip p l b C)^2+(forceLip p l b C)^2*(t-past p e) < H)
    (hi : 1+i+j < J p e) (hf : H ≤ μ p i) (hs : H ≤ e*μ p j) :
    ‖dagger P‖⁻¹ ≤ Real.exp (-(a*(t-past p e)))*(rootLip p+1) := by
  obtain ⟨v,hv,hv',hw⟩ := final_direction P hi
  rw [h.leaf,hv,sub_self,map_zero,add_zero] at hw
  have h₀ := hd.final_small hg hn hu ht hh hf hs hw
  have h₁ := hP.dagger_lower (par 0 v)
  rw [par_norm,h.leaf,hv,sub_self,map_zero,add_zero] at h₁
  rw [inv_le_iff_one_le_mul₀ hP.inverse_pos]
  apply (mul_le_mul_iff_left₀ hv').mp
  rw [one_mul]
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₀ (norm_nonneg _)).trans_eq (by ring))

theorem least_gain (g : ForceJets p l K b C M)
    (hπ : p.L = Real.pi) (hB : 1 ≤ p.B) (ha : r ∈ Ioo 0 (1/6)) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ {n t u E₀ N δ A κ P},
      HeatBasis p n e E₀ A κ t u P → Split P →
      ColumnData p l K b C M δ N e A → EntranceData p n κ →
      0 < n → ‖u‖ < 2*p.r → t ∈ stepInterval p e →
      ‖dagger P‖⁻¹ ≤ expM p e (-((1-5*r)*(e*(t-past p e))))*(rootLip p+1) := by
  filter_upwards [terminal_rows hπ hB ha,terminal_margin hπ hB g.order ha.1
    (forceLip p l b C)] with e he hx n t u E₀ N δ A κ P h hP hd hg hn hu ht
  obtain ⟨i,j,hi,hf,hs⟩ := he
  refine (h.least hP hd hg hn hu ht (hx t ht) hi hf hs).trans_eq ?_
  unfold expM
  congr 2
  ring

end FoldManifolds
