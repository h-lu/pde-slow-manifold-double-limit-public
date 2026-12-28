module
public import Solution.PacketBand.Prices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Each frequency block reproduces the whole prescribed low vector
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

def bandCopy (p : Data) (n : ℕ) (e a : ℝ) (v : X) (i : Fin (J p e+1)) : X :=
  ∑ m : Fin (J p e), tone p e a v (carrier n i m) m.val

namespace BandReady
variable (h : BandReady p n e a)
include h

theorem cross (hj : j < J p e) (v : X)
    (hi : A₀ < A₁ ∨ A₀ = A₁ ∧ B₀ < B₁) :
    pulseForm p e a j (tone p e a v (carrier n A₀ B₀) B₀.val)
      (tone p e a v (carrier n A₁ B₁) B₁.val) = 0 :=
  h.box.form_disjoint (carrier_order h.above hi hj) _ _ _

theorem separate (hj : j < J p e) (v : X) (hi : A₀ < A₁) :
    pulseForm p e a j (bandCopy p n e a v A₀) (bandCopy p n e a v A₁) = 0 := by
  rw [bandCopy,bandCopy,h.box.form_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [pulseForm_comm,h.box.form_sum]
  apply Finset.sum_eq_zero
  intro m _
  rw [pulseForm_comm]
  exact h.cross hj v (.inl hi)

theorem copy_form (hj : j < J p e) (hv : v 0 = 0) (i : Fin (J p e+1)) :
    pulseForm p e a j (bandCopy p n e a v i) (bandCopy p n e a v i) = shortHeat p e v j := by
  rw [bandCopy,h.box.form_diag]
  · rw [Finset.sum_eq_single (⟨j,hj⟩ : Fin (J p e))]
    · exact (h.box.tone_value h.width h.positive (h.base i ⟨j,hj⟩ hj) (h.base i ⟨j,hj⟩ hj)
        (h.time (site _ _)) hv).trans (ite_eq_left rfl)
    · intro k _ hk
      rw [h.box.tone_value h.width h.positive (h.base _ _ hj) (h.base _ _ k.isLt)
        (h.time (site _ _)) hv,ite_eq_right (fun h₀ => hk (Fin.ext h₀))]
    exact fun h => (h (Finset.mem_univ _)).elim
  intro k m hk
  rcases lt_or_gt_of_ne hk with hl|hl
  · exact h.cross hj v (.inr ⟨rfl,hl⟩)
  rw [pulseForm_comm]
  exact h.cross hj v (.inr ⟨rfl,hl⟩)

omit h in
theorem copy_tail (a : ℝ) (v : X) (i : Fin (J p e+1)) (hj : j < n) :
    bandCopy p n e a v i j = 0 := by
  change coeffCL j _ = _
  rw [bandCopy,map_sum]
  exact Finset.sum_eq_zero fun m _ => twoTone_tail (hj.trans_le (site i m)) _ _

theorem copy_size (v : X) (i : Fin (J p e+1)) :
    ‖bandCopy p n e a v i‖ ≤ (J p e:ℝ) * Real.sqrt (toneAllowance p n e a v) := by
  unfold bandCopy
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun m _ => h.tone_size i m v)

end BandReady

end FoldManifolds
