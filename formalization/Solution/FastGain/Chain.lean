module
public import Solution.FastGain.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An integer number of shifts reaches every real Sobolev order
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

def riseFactor (p : Data) := 1+12*‖unitWeightsX p‖
def riseLength (p : Data) := ⌈2*p.h⌉₊
def riseCost (p : Data) := riseFactor p ^ riseLength p

theorem riseFactor_one (p : Data) : 1 ≤ riseFactor p :=
  le_add_of_nonneg_right (by positivity)

theorem riseCost_one (p : Data) : 1 ≤ riseCost p :=
  one_le_pow₀ (riseFactor_one p)

theorem FastDriven.smooth_steps (h : FastDriven p n l u V x f) (hV : FastBox p l u V)
    (hb : b ≤ 1/2) (hr : l ≤ r) (hA : 0 ≤ A)
    (hx : ∀ t ∈ Icc r u, ‖roll p (-p.h) b l x t‖ ≤ A)
    (hf : ∀ t ∈ Icc r u, ‖roll p p.h b l f t‖ ≤ A)
    (m : ℕ) (ht : t ∈ Icc (r+m) u) :
    ‖roll p (min p.h (-p.h+(m:ℝ))) b l x t‖ ≤ riseFactor p^m * A := by
  induction m generalizing t with
  | zero =>
    have hh : -p.h ≤ p.h := by linarith [hV.hh]
    simp only [Nat.cast_zero,add_zero,min_eq_right hh,pow_zero,one_mul] at ht ⊢
    exact hx t ht
  | succ m ih =>
    rw [Nat.cast_succ,← add_assoc] at ht ⊢
    let i := min p.h (-p.h+(m:ℝ))
    have hi : i ∈ Icc (-p.h) p.h :=
      ⟨le_min (by linarith [hV.hh]) (le_add_of_nonneg_right (Nat.cast_nonneg _)),min_le_left _ _⟩
    have ha : A ≤ riseFactor p^m * A :=
      le_mul_of_one_le_left hA (one_le_pow₀ (riseFactor_one p))
    have hd : min p.h (-p.h+m+1) ≤ min p.h (i+1) := by
      apply le_min (min_le_left _ _)
      unfold i
      rw [← min_add_add_right]
      exact min_le_min (by linarith) le_rfl
    have hh : r+m ∈ Icc l u :=
      ⟨hr.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)),by linarith [ht.1,ht.2]⟩
    have hi' (s : ℝ) (hs : s ∈ Icc (r+m) u) :
        ‖roll p i b l (fun t => fastProduct p n (V t) (x t) + f t) s‖ ≤
        2*(riseFactor p^m*A) := by
      have hu := Icc_subset_Icc_left (le_add_of_nonneg_right (Nat.cast_nonneg m) (a := r)) hs
      refine (loading hV _ hi _ _ _ (Icc_subset_Icc_left hr hu)).trans ?_
      have hm : ‖roll p i b l f s‖ ≤ A :=
        (norm_lower_le p hi.2 _).trans (by simpa only [roll,Function.comp_apply,lower_self] using hf s hu)
      linarith only [show ‖roll p i b l x s‖ ≤ _ from ih hs,hm,ha,hA]
    refine (fast_raise h hV.hπ hb hi.2 hd hh (fun _ hs => ih hs) hi' ht).trans ?_
    rw [pow_succ]
    unfold riseFactor at *
    linarith only [hA.trans ha]

end FoldManifolds
