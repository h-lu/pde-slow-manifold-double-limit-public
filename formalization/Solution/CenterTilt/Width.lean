module
public import Solution.CenterTilt.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit transverse width for every pure fast perturbation of mean one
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


def normalWidth (p : Data) (e t : ℝ) := e^3 / (18 * tiltWeight p e t)

theorem normalWidth_range (he : e ∈ Ioc 0 1) (ht : past p e ≤ t) :
    normalWidth p e t ∈ Ioc 0 1 := by
  have h₀ := he.1
  have h₁ := tiltWeight_pos p e t
  exact ⟨div_pos (by positivity) (by positivity), (div_le_one (by positivity)).mpr
    ((pow_le_one₀ h₀.le he.2).trans (by linarith [tiltWeight_ge ht]))⟩

theorem aMean_add_one (x : E) (hv : w 0 = 1) (a : ℝ) :
    aMean (x+a • pt w 0) = aMean x+a := by
  rw [aMean,aMean,WithLp.add_fst,WithLp.smul_fst,pt_fst,lp.coeFn_add,Pi.add_apply,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hv,mul_one]

theorem Located.transverse_bound (g : Located p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀ c)
    (h : HeatBasis p n e E₀ φ κ₀ (m₀.τ c) c P₁)
    (hw : w 0 = 1) (v : D) (d : ℝ) :
    normalWidth p e (m₀.τ c) * |d| ≤ ‖P₁ v+d • pt w 0‖ := by
  let y := P₁ v+d • pt w 0
  have he := h.ep.1
  have hb := tiltWeight_ge (g.step g.site).1.le
  have ha : |d| ≤ ‖y‖ + |aMean (P₁ v)| := by
    have hi : |aMean y| ≤ ‖y‖ := (coord_le _ _).trans (WithLp.norm_fst_le _ _)
    rw [show aMean y = _ from aMean_add_one _ hw d] at hi
    have hl := abs_sub (aMean (P₁ v)+d) (aMean (P₁ v))
    rw [add_sub_cancel_left] at hl
    exact hl.trans (add_le_add_left hi _)
  have ht : ‖(P₁ v).snd‖ ≤ ‖y‖ := by
    have hi : ‖y.snd‖ ≤ ‖y‖ := WithLp.norm_snd_le _ _
    have hy : y.snd = (P₁ v).snd := by
      rw [show y = P₁ v+d • pt w 0 from rfl,WithLp.add_snd,WithLp.smul_snd,pt_snd,
        smul_zero,add_zero]
    rwa [hy] at hi
  rw [normalWidth,div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
  change e^3*|d| ≤ ‖y‖ * _
  have h₁ := mul_le_mul_of_nonneg_right ((pow_le_one₀ he.le h.ep.2 (n := 3)).trans hb)
    (norm_nonneg y)
  have h₂ := mul_le_mul_of_nonneg_left ht (show 0 ≤ tiltWeight p e (m₀.τ c) by linarith)
  linarith only [h₁,h₂,g.fast_control h v,mul_le_mul_of_nonneg_left ha (pow_nonneg he.le 3)]

end FoldManifolds
