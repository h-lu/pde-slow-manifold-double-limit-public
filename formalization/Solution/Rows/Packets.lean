module
public import Solution.Rows.Gram
public import Solution.Mixed.KernelBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cross inner products from spectral separation away from a moving slow rate
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e M L D : ℝ} {m j k n : ℕ}

variable {a : ℕ → ℝ} {x y : X} {v : ℕ → X}

theorem selectRows_inner (S : ℕ → Prop) (x y : X) :
    inner ℝ (selectRows S x) y = inner ℝ x (selectRows S y) := by
  apply HasSum.unique (coord_inner _ y)
  exact (coord_inner x _).congr_fun fun j => by by_cases h : S j <;> simp [selectRows_apply,h]

theorem inner_partition (S : ℕ → Prop) (x y : X) :
    inner ℝ x y ≤ ‖selectRows S x‖*‖y‖ + ‖x‖*‖selectRows (fun i => ¬S i) y‖ := by
  have he : inner ℝ x y =
      inner ℝ (selectRows S x) y + inner ℝ x (selectRows (fun i => ¬S i) y) := by
    rw [selectRows_inner,← inner_add_right,selectRows_add_compl]
  rw [he]
  exact add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)

structure Packet (p : Data) (e : ℝ) (a : ℕ → ℝ) (j : ℕ) (D : ℝ) (x : X) : Prop where
  norm : ‖x‖ ≤ D/j
  away : ∀ S : ℕ → Prop, ∀ A > 0, (∀ i, S i → A ≤ |a i-slowRate p e j|) →
    ‖selectRows S x‖ ≤ D * (e*μ p 1/2)/A

theorem slowRate_diff (p : Data) (e : ℝ) (j k : ℕ) :
    slowRate p e k - slowRate p e j = e*μ p 1*((k:ℝ)^2-(j:ℝ)^2) := by
  rw [slowRate,slowRate,μ_eq_mul_sq p k,μ_eq_mul_sq p j]
  ring

theorem Packet.cross (hx : Packet p e a j D x) (hy : Packet p e a k D y)
    (hL : 0 < p.L) (he : 0 < e) (hj : 0 < j) (hjk : j < k) (hD : 0 ≤ D) :
    inner ℝ x y ≤ D^2*crossWeight j k := by
  have h₀ := μ_pos p hL one_pos
  have hk := hj.trans hjk
  have ht : (j:ℝ) < k := by exact_mod_cast hjk
  have h₁ : 0 < (k:ℝ)^2-(j:ℝ)^2 := by
    nlinarith [show 0 < (j:ℝ) by positivity]
  let A := (slowRate p e k - slowRate p e j)/2
  let S := fun i => A ≤ |a i-slowRate p e j|
  have ha : 0 < A := by unfold A; rw [slowRate_diff]; positivity
  have hh (i) (hi : ¬S i) : A ≤ |a i-slowRate p e k| := by
    have hu := (abs_lt.mp (lt_of_not_ge hi)).2
    unfold A at *
    linarith only [hu,neg_le_abs (a i-slowRate p e k)]
  have hx' := hx.away S A ha (fun _ hi => hi)
  have hy' := hy.away (fun i => ¬S i) A ha hh
  refine (inner_partition S x y).trans ((add_le_add
    (mul_le_mul hx' hy.norm (norm_nonneg _) (by positivity))
    (mul_le_mul hx.norm hy' (norm_nonneg _) (by positivity))).trans_eq ?_)
  have ht' := sub_pos.mpr ht
  unfold A crossWeight
  rw [slowRate_diff]
  field_simp
  ring

theorem packet_sum (hL : 0 < p.L) (he : 0 < e) (hm : 0 < m) (hD : 0 ≤ D)
    (hv : ∀ j ∈ Ico m n, Packet p e a j D (v j)) :
    ‖∑ j ∈ Finset.Ico m n, v j‖ ≤ 8*D * logLoss p m := by
  refine GramBound.bound ⟨hD,fun j hj => (hv j hj).norm,fun j hj k hk => ?_⟩ hm p
  exact (hv j hj).cross (hv k ⟨hj.1.trans (Nat.le_of_succ_le hk.1),hk.2⟩)
    hL he (hm.trans_le hj.1) hk.1 hD


end FoldManifolds

