module
public import Solution.CenterCost.Interior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Speed, low projection and mean at a stationary center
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

namespace Located
variable (g : Located p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀ c)
include g

theorem speed_zero : (stoppedSpeed p n e m₀ c).snd 0 = 0 := by
  rw [g.slow_speed g.site,μ_zero,mul_zero,neg_zero,zero_mul,zero_add,feedback,slowProduct,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,P_apply,Q_vanish,ite_self,mul_zero]

theorem time_cut :
    ‖P m (stoppedSpeed p n e m₀ c + pt 0 (flat (-e))).snd‖ ≤ 3 := by
  rw [WithLp.add_snd,pt_snd,P_add,P_flat]
  refine (norm_add_le _ _).trans ?_
  rw [norm_flat,abs_neg,abs_of_pos g.box.he.1]
  linarith [g.speed_cut g.site g.load,g.box.one]

variable (h : HeatBasis p n e E₀ φ κ₀ (m₀.τ c) c P₁)
include h

theorem value (v : D) :
    P₁ v = v.fst • (stoppedSpeed p n e m₀ c + pt 0 (flat (-e))) +
      (rootCol p n e φ κ₀ (m₀.τ c) c (low p e v.snd) + slowAxis (v.snd-low p e v.snd)) := by
  have hv : rootTime p n e φ κ₀ c (m₀.τ c) = stoppedSpeed p n e m₀ c := (g.root_time g.site).deriv
  conv_lhs => rw [par_split v,map_add,map_smul,h.time,hv,h.leaf]

theorem slow_mean (v : D) : (P₁ v).snd 0 = v.fst*(-e) := by
  rw [g.value h v,WithLp.add_snd,WithLp.smul_snd,WithLp.add_snd,pt_snd,WithLp.add_snd]
  change (v.fst • ((stoppedSpeed p n e m₀ c).snd + flat (-e)) +
      (quadSlow p n e φ κ₀ c (low p e v.snd) (m₀.τ c) + ext (v.snd-low p e v.snd))) 0 = _
  have ht := (g.track g.site).slow_zero (low p e v.snd)
    (right_mem_Icc.mpr (g.step g.site).1.le)
  simp only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ht,
    ext_zero_apply,g.speed_zero,flat_apply,ite_true,zero_add,add_zero]

theorem clock_bound (v : D) : e*|v.fst| ≤ ‖(P₁ v).snd‖ := by
  have ht := coord_le (P₁ v).snd 0
  rwa [g.slow_mean h,abs_mul,abs_neg,abs_of_pos g.box.he.1,mul_comm] at ht

theorem cut_bound (v : D) :
    ‖P m (quadSlow p n e φ κ₀ c (low p e v.snd) (m₀.τ c))‖ ≤
      ‖(P₁ v).snd‖ + 3*|v.fst| := by
  have hi := norm_P_le m (P₁ v).snd
  conv_lhs at hi => rw [g.value h v,WithLp.add_snd,WithLp.smul_snd,WithLp.add_snd]
  change ‖P m (v.fst • (stoppedSpeed p n e m₀ c + pt 0 (flat (-e))).snd +
    (quadSlow p n e φ κ₀ c (low p e v.snd) (m₀.τ c) + ext (v.snd-low p e v.snd)))‖ ≤ _ at hi
  rw [P_add,P_add,g.cut.omits,add_zero,P_smul] at hi
  have ht := norm_sub_le
    (v.fst • P m (stoppedSpeed p n e m₀ c + pt 0 (flat (-e))).snd +
      P m (quadSlow p n e φ κ₀ c (low p e v.snd) (m₀.τ c)))
    (v.fst • P m (stoppedSpeed p n e m₀ c + pt 0 (flat (-e))).snd)
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at ht
  exact ht.trans (add_le_add hi ((mul_le_mul_of_nonneg_left g.time_cut (abs_nonneg _)).trans_eq
    (mul_comm _ _)))

end Located

end FoldManifolds
