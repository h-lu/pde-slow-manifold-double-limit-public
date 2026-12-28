module
public import Solution.PacketBand.Copy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Superposing equal copies with unit quadratic mass
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n k j m : ℕ} {e a b d l r u s t τ i T N C K V R : ℝ}
  {x y z f g G L : ℝ → X} {v w : X} {Y Z H F Y' Z' : Path} {m₀ : Frame}
  {c c' w₀ w₁ : W} {α : ℝ → ℝ} {κ : Critical} {ν : ℕ → ℝ}
variable {w' w₂ : X} {W₀ : ℝ → X} {A B D E₀ M₀ : ℝ}
variable {i₀ j₀ k₀ k₁ r₀ r₁ l₀ : ℕ} {X₀ X₁ X₂ : X} {a₀ b₀ c₀ a₁ b₁ : ℝ}
variable {H₀ : ℕ} {I I' : Fin (H₀+1)} {J₀ J₁ : Fin H₀}
variable {A₀ A₁ : Fin (J p e+1)} {B₀ B₁ : Fin (J p e)} {F₀ : Fin (J p e+1) → ℝ}

def bandInput (p : Data) (n : ℕ) (e a : ℝ) (v : X) (c : Fin (J p e+1) → ℝ) :=
  ∑ i, c i • bandCopy p n e a v i

def unitWeights {m : ℕ} (c : Fin m → ℝ) := ∑ i, (c i)^2 = 1

theorem unitWeights.le {c : Fin m → ℝ} (h : unitWeights c) (i : Fin m) :
    |c i| ≤ 1 := by
  have hh := Finset.single_le_sum (s := Finset.univ) (f := fun j => c j^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [show ∑ j, c j^2 = 1 from h] at hh
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

namespace BandReady
variable (h : BandReady p n e a)
include h

theorem encoded (hv : v 0 = 0) (hc : unitWeights F₀) :
    Encodes p e a (bandInput p n e a v F₀) v := by
  intro j hj
  change pulseForm p e a j (bandInput p n e a v F₀) (bandInput p n e a v F₀) = _
  rw [bandInput,h.box.form_diag]
  · simp only [h.box.form_scale,h.copy_form hj hv,← sq,← Finset.sum_mul,
      show ∑ i, (F₀ i)^2 = 1 from hc,one_mul]
  intro i m hi
  rw [h.box.form_scale]
  rcases lt_or_gt_of_ne hi with hl|hl
  · rw [h.separate hj v hl,mul_zero]
  rw [pulseForm_comm,h.separate hj v hl,mul_zero]

omit h in
theorem input_tail (a : ℝ) (v : X) (F₀ : Fin (J p e+1) → ℝ) (hj : j < n) :
    bandInput p n e a v F₀ j = 0 := by
  change coeffCL j _ = _
  rw [bandInput,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,coeffCL_apply,copy_tail a v i hj,smul_zero]

theorem inactive (v : X) (F₀ : Fin (J p e+1) → ℝ) :
    P n (bandInput p n e a v F₀) = 0 := by
  apply eq_of_coords
  intro j
  rw [P_apply]
  split
  · next hk =>
    exact input_tail a v F₀ (hk.resolve_left h.finite.ne')
  · rfl

theorem input_size (v : X) (hc : unitWeights F₀) :
    ‖bandInput p n e a v F₀‖ ≤
      ((J p e:ℝ)+1) * ((J p e:ℝ)*Real.sqrt (toneAllowance p n e a v)) := by
  unfold bandInput
  refine (norm_sum_le _ _).trans ?_
  have hi (i : Fin (J p e+1)) : ‖F₀ i • bandCopy p n e a v i‖ ≤
      (J p e:ℝ)*Real.sqrt (toneAllowance p n e a v) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc.le _)).trans (h.copy_size v i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

end BandReady

end FoldManifolds

