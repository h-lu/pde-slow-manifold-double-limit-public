module
public import Solution.Assembly.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite induction over the entire preceding path
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e τ t D A B U P R : ℝ} {j k n m : ℕ} {a d b : ℕ → ℝ}
  {v : ℕ → E} {Y Z : ℕ → Path}
variable {C : ℝ}

/-- The component not carried by the mixed columns is estimated as a whole.
In the rank comparison this includes the entire omitted part of the longer prefix. -/
structure Assembly (p : Data) (e τ : ℝ) (n : ℕ) (D U R A B C P : ℝ) (a d b : ℕ → ℝ)
    (Y Z : ℕ → Path) : Prop where
  gate : AssemblyGate p e D U R
  datum : SquareBound (J p e) n A a
  label : SquareBound (J p e) n R d
  errors : SquareBound (J p e) n B b
  size : 0 ≤ P
  allowance : C + 6*D*B + 4*U*A ≤ P/2
  part : ∀ k ∈ Icc (J p e) n, ∀ t ∈ stepInterval p e,
    ‖pastWeight p e τ (k-1) t • Z k t -
      ∑ j ∈ Finset.Ico (J p e) k, restoreWeight p e τ k j t • Y j t‖ ≤ C
  column : ∀ j ∈ Ico (J p e) n, PrefixBound p e τ j P (Z j) → ∀ t ∈ stepInterval p e,
    ResponseColumn p e j D U P (a j) (d j) (b j) (Y j t)

namespace Assembly
variable (h : Assembly p e τ n D U R A B C P a d b Y Z)
include h

theorem prefix_bound (hk : k ∈ Icc (J p e) n) : PrefixBound p e τ k P (Z k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro t ht
    let v := fun j => restoreWeight p e τ k j t • Y j t
    have hc (j) (hj : j ∈ Ico (J p e) k) :
        ResponseColumn p e j D U P (a j) (d j) (b j) (v j) := by
      have hn : j < n := hj.2.trans_le hk.2
      have h' : j ∈ Ico (J p e) n := ⟨hj.1,hn⟩
      exact (h.column j h' (ih j hj.2 ⟨hj.1,hn.le⟩) t ht).scale h.gate.ep.le h.gate.exp_nn
        h.size (h.errors.pos j h') (restoreWeight_bound p h.gate.ep.le τ t hj.2)
    have hs := ResponseColumn.sum h.gate.order h.gate.length h.gate.ep (J_pos p e)
      h.gate.exp_nn h.gate.uniform h.size (h.datum.restrict le_rfl hk.2)
      (h.label.restrict le_rfl hk.2) (h.errors.restrict le_rfl hk.2) hc
    have hm := norm_le_norm_sub_add (pastWeight p e τ (k-1) t • Z k t)
      (∑ j ∈ Finset.Ico (J p e) k, v j)
    have hp := hm.trans (add_le_add (h.part k hk t ht) hs)
    rw [norm_smul,Real.norm_of_nonneg (pastWeight_pos _ _ _ _ _).le] at hp
    linarith only [hp,h.allowance,mul_le_mul_of_nonneg_right h.gate.decay h.size,
      mul_le_mul_of_nonneg_right h.gate.radius h.size]

theorem columns (hj : j ∈ Ico (J p e) n) (ht : t ∈ stepInterval p e) :
    ResponseColumn p e j D U P (a j) (d j) (b j) (Y j t) :=
  h.column j hj (h.prefix_bound ⟨hj.1,hj.2.le⟩) t ht

theorem observe (hτ : τ ∈ stepInterval p e) (hk : k ∈ Icc (J p e) n) : ‖Z k τ‖ ≤ P := by
  simpa only [pastWeight,tilt_self,min_self,one_mul] using h.prefix_bound hk τ hτ

theorem remainder {T : ℝ} (hτ : τ ∈ stepInterval p e) (hm : J p e ≤ m)
    (hb : SquareBound m n T b) :
    ‖∑ j ∈ Finset.Ico m n, (Y j τ - selectedSlow j (Y j τ))‖ ≤
      rowSumCost p*(D*P)*logLoss p m+2*(D*T) :=
  ResponseColumn.remainder h.gate.order h.gate.length h.gate.ep ((J_pos p e).trans_le hm)
    h.gate.exp_nn h.size hb (fun _ hj => h.columns ⟨hm.trans hj.1,hj.2⟩ hτ)

end Assembly

theorem PrefixBound.smaller {Z : Path} (he : 0 < e) (h : PrefixBound p e τ j P Z)
    (hj : j ≤ k) : PrefixBound p e τ k P Z := by
  intro t ht
  exact (mul_le_mul_of_nonneg_right (pastWeight_antitone p he.le τ t
    (Nat.sub_le_sub_right hj 1)) (norm_nonneg _)).trans (h t ht)

theorem restoreWeight_tilt (p : Data) (e τ t : ℝ) (k j : ℕ) (x : E) :
    restoreWeight p e τ k j t • tilt p e τ j t • x = pastWeight p e τ (k-1) t • x := by
  rw [smul_smul,restoreWeight,div_mul_cancel₀ _ (tilt_pos _ _ _ _ _).ne']

end FoldManifolds
