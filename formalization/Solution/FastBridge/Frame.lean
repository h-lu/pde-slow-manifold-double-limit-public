module
public import Solution.FastBridge.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The homogeneous solution launched at the constant field one
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}

structure FastBox (p : Data) (l u : ℝ) (V : ℝ → X) : Prop where
  hh : 1/2 < p.h
  hπ : p.L = Real.pi
  interval : l ≤ u
  cont : ContinuousOn V (Icc l u)
  light : ∀ t ∈ Icc l u, multSize p (V t) ≤ 1/1000

def FastDriven (p : Data) (n : ℕ) (l u : ℝ) (V x f : ℝ → X) :=
  Diffusion (μ p) l u x (fun t => fastProduct p n (V t) (x t) + f t)

def terminalRatio (x y : ℝ → X) (u : ℝ) := x u 0 / y u 0

structure Principal (p : Data) (n : ℕ) (l u : ℝ) (V y : ℝ → X) : Prop where
  box : FastBox p l u V
  law : FastDriven p n l u V y 0
  start : y l = flat 1


namespace FastBox
variable (h : FastBox p l u V)
include h

theorem length : 0 < p.L := h.hπ.symm ▸ Real.pi_pos

theorem mult (n : ℕ) (ht : t ∈ Icc l u) (w : X) :
    ‖fastProduct p n (V t) w‖ ≤ ‖w‖/1000 :=
  (fastProduct_size h.hh h.length _ _).trans
    ((mul_le_mul_of_nonneg_right (h.light _ ht) (norm_nonneg _)).trans_eq (by ring))

theorem homogeneous (n : ℕ) : ∃ y, Principal p n l u V y := by
  let r := fun (t : ℝ) (v : E) => pt (fastProduct p n (V t) v.fst) 0
  have hr : ContinuousOn (Function.uncurry r) (Icc l u ×ˢ univ) := by
    have hx : ContinuousOn (fun z : ℝ × E => V z.1) (Icc l u ×ˢ univ) :=
      h.cont.comp continuousOn_fst fun _ hz => hz.1
    have hy : Continuous (fun z : ℝ × E => z.2.fst) := fastCL.continuous.comp continuous_snd
    exact pt_continuousOn ((projectionCL n).continuous.comp_continuousOn
      (((productCL h.hh h.length).continuous.comp_continuousOn hx).clm_apply
        hy.continuousOn)) continuousOn_const
  have hk (t : ℝ) (ht : t ∈ Icc l u) (x y : E) :
      ‖r t x-r t y‖ ≤ (1/1000:ℝ) * ‖x-y‖ := by
    dsimp only [r]
    rw [pt_sub,sub_self,pt_fast_norm,← fastProduct_sub_right h.hh h.length]
    exact (h.mult n ht _).trans ((div_le_div_of_nonneg_right (WithLp.norm_fst_le _ (x-y))
      (by norm_num)).trans_eq (by ring))
  obtain ⟨F,hF,hg⟩ := exists_duhamel p 1 h.interval hr (by norm_num) hk (pt (flat 1) 0)
  refine ⟨fun t => (duhamel p 1 l (pt (flat 1) 0) F t).fst,h,?_,by simp⟩
  have he := ((evolution_of_duhamel p zero_le_one h.interval hF (pt (flat 1) 0)).change_source
    (fun t ht => hg t ht)).fast_heat
  unfold FastDriven
  simpa only [Pi.zero_apply,add_zero] using! he

end FastBox

end FoldManifolds
