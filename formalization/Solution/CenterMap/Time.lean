module
public import Solution.CenterMap.Pull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cancellation of moving time in the pulled back heat derivative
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
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}

theorem pullHeat_deriv (hp : HasDerivAt φ d 0)
    (hz : ∀ j < m, HasDerivAt (fun s => z s j)
      (v j - e*μ p j*d*z 0 j) 0) :
    HasDerivAt (fun s => pullHeat p e m (φ s) (z s)) (pullHeat p e m (φ 0) v) 0 := by
  let f := fun j (s : ℝ) => (Real.exp (e*μ p j*(φ s-past p e))*z s j) • axis j
  let f' := fun j => (Real.exp (e*μ p j*(φ 0-past p e))*v j) • axis j
  have hd (j : ℕ) (hj : j ∈ Finset.range m) : HasDerivAt (f j) (f' j) 0 := by
    have ht := ((hp.sub_const (past p e)).const_mul (e*μ p j)).exp
    convert (ht.mul (hz j (Finset.mem_range.mp hj))).smul_const (axis j) using 1
    unfold f'
    congr 1
    ring
  have hi : (fun s => pullHeat p e m (φ s) (z s)) = ∑ j ∈ Finset.range m, f j := by
    funext s; rw [Finset.sum_apply]; rfl
  rw [hi]
  exact HasDerivAt.sum hd

def centerLine (c v : W) (s : ℝ) := c+s • v

@[simp] theorem centerLine_zero (c v : W) : centerLine c v 0 = c := by simp [centerLine]

theorem centerLine_deriv (c v : W) : HasDerivAt (centerLine c v) v 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add c

theorem centerLine_eventually (hc : ‖c‖ < r) (v : W) :
    ∀ᶠ t in 𝓝 (0:ℝ), ‖centerLine c v t‖ < r :=
  (centerLine_deriv c v).continuousAt.norm.eventually (gt_mem_nhds (by simpa using hc))

theorem centerLine_low (hc : low p e c = c) (hv : low p e v₀ = v₀) (s : ℝ) :
    low p e (centerLine c v₀ s) = centerLine c v₀ s :=
  low_move hc hv s

theorem par_ray {y : ℝ → W} (hp : HasDerivAt φ d t) (hv : HasDerivAt y v₀ t) :
    HasDerivAt (fun s => par (φ s) (y s)) (par d v₀) t :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ W).symm.hasFDerivAt.comp_hasDerivAt t (hp.prodMk hv)

end FoldManifolds
