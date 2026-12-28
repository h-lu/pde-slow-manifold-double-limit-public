module
public import Solution.QuadPulse.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniformly slow growth for general label columns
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
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}

theorem FastDriven.forward (hx : FastDriven p n l u V x f) (h : FastBox p l u V)
    (hi : i ∈ Icc (-p.h) p.h) (hB : 0 ≤ B)
    (hf : ∀ t ∈ Icc l u, ‖lower p i (f t)‖ ≤ B) (ht : t ∈ Icc l u) :
    ‖roll p i (-1/100) l x t‖ ≤ 2*(‖lower p i (x l)‖+100*B) := by
  obtain ⟨D,hD,hd,hh⟩ := ((Diffusion.observe hx hi.2)).maximum (1/100)
  have hν (j : ℕ) : 1/100 ≤ μ p j+1/100 := by linarith [μ_nonneg p j]
  have he (x : ℝ → X) (t : ℝ) : ‖roll p i (-1/100) l x t‖ =
      fieldNorm (1/100) l (lower p i ∘ x) t := by
    rw [roll_norm hi.2,fieldNorm,fieldWeight,neg_div]
    rfl
  have hc := hh _ (by norm_num) hν (D/1000+B) (by positivity) (fun r hr => by
    rw [← he]
    refine (FastDriven.loading h n hi (-1/100) x f hr).trans (add_le_add ?_ ?_)
    · rw [he]
      exact div_le_div_of_nonneg_right (hd _ hr) (by norm_num)
    · rw [roll_norm hi.2]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (sub_nonneg.mpr hr.1)))).trans (hf _ hr))
  rw [he]
  simp only [Function.comp_apply] at hc
  exact (hd _ ht).trans (by linarith only [hc,hD])

theorem QuadTrack.general (g : QuadTrack p d₀ n K b C M δ N e a u R A φ κ₀ c)
    (hi : i ∈ Icc (-p.h) p.h) (v : W) (ht : t ∈ Icc (past p e) u) :
    ‖roll p i (-1/100) (past p e) (quadFast p n e φ κ₀ c v) t‖ ≤ 606*‖lower p i (ext v)‖ := by
  have hd := (g.fast_eq v).forward g.orbit.box hi
    (show 0 ≤ 3*‖lower p i (ext v)‖ by positivity) (fun s hs => by
      refine (g.cross_bound hi _ hs).trans ?_
      linarith only [g.slow_bound v hi hs]) ht
  exact hd.trans (by linarith only [g.entry hi v])

end FoldManifolds

