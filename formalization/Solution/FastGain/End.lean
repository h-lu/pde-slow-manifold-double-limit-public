module
public import Solution.FastGain.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong terminal remainder after matching just one fast mean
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
variable {ι δ₀ ι' T₀ T₁ : ℝ}

theorem FastDriven.smoothing (h : FastDriven p n l u V x f) (hV : FastBox p l u V)
    (hb : b ≤ 1/2) (hr : l ≤ r) (hA : 0 ≤ A)
    (hx : ∀ t ∈ Icc r u, ‖roll p (-p.h) b l x t‖ ≤ A)
    (hf : ∀ t ∈ Icc r u, ‖roll p p.h b l f t‖ ≤ A)
    (ht : t ∈ Icc (r+riseLength p) u) :
    ‖roll p p.h b l x t‖ ≤ riseCost p * A := by
  have hh := h.smooth_steps hV hb hr hA hx hf _ ht
  rwa [min_eq_left (show p.h ≤ -p.h+(riseLength p:ℝ) by
    unfold riseLength; linarith [Nat.le_ceil (2*p.h)])] at hh

theorem Principal.complement (h : Principal p n l u V y)
    (hx : FastDriven p n l u V x f) (hb : b ∈ Icc (1/100) (1/2))
    (hB : 0 ≤ B) (hf : ∀ t ∈ Icc l u, ‖roll p (-p.h) b l f t‖ ≤ B)
    (hr : l ≤ r) (hu : r+riseLength p ≤ u)
    (hA : 2*(‖FoldManifolds.lower p (-p.h) (Q (x l))‖ + 102*B) ≤ A)
    (hg : ∀ t ∈ Icc r u, ‖roll p p.h b l f t‖ ≤ A) :
    Real.exp (b*(u-l)) * ‖x u-terminalRatio x y u • y u‖ ≤ riseCost p * A := by
  have hi : -p.h ∈ Icc (-p.h) p.h := ⟨le_rfl,by linarith [h.box.hh]⟩
  have hw := (h.subtract hx (terminalRatio x y u)).smoothing h.box hb.2 hr
    ((by positivity : 0 ≤ 2*(‖FoldManifolds.lower p (-p.h) (Q (x l))‖ + 102*B)).trans hA)
    (fun _ ht => (hx.principal h.box h hi hb hB hf (Icc_subset_Icc_left hr ht)).trans hA)
    hg (right_mem_Icc.mpr hu)
  rwa [roll_norm le_rfl,lower_self,Pi.sub_apply,Pi.smul_apply] at hw

end FoldManifolds
