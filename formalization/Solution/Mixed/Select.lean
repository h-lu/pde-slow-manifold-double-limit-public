module
public import Solution.Mixed.Decay
public import Solution.Mixed.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinate restrictions in the three parts of the mixed problem
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


def rowMask (S : ℕ → Prop) (k : ℕ) : ℝ := if S k then 1 else 0

theorem rowMask_le (S : ℕ → Prop) (k : ℕ) : |rowMask S k| ≤ 1 := by
  unfold rowMask; split <;> simp

def selectRows (S : ℕ → Prop) := diagonalCL (rowMask_le S)

theorem selectRows_apply (S : ℕ → Prop) (u : X) (k : ℕ) :
    selectRows S u k = if S k then u k else 0 := by
  change diagonal (rowMask S) u k = _
  rw [diagonal_apply (rowMask_le S),rowMask]
  split <;> simp

theorem selectRows_norm (S : ℕ → Prop) (u : X) : ‖selectRows S u‖ ≤ ‖u‖ :=
  (diagonal_norm_le (rowMask_le S) _).trans_eq (one_mul _)

theorem selectRows_add_compl (S : ℕ → Prop) (u : X) :
    selectRows S u + selectRows (fun j => ¬S j) u = u :=
  eq_of_coords fun j => by by_cases h : S j <;> simp [selectRows_apply,h]

theorem selectRows_compl_sub (S : ℕ → Prop) (u : X) :
    u - selectRows S u = selectRows (fun j => ¬S j) u :=
  sub_eq_iff_eq_add.mpr ((selectRows_add_compl S u).symm.trans (add_comm _ _))

theorem selectRows_single (j : ℕ) (u : X) : selectRows (· = j) u = u j • axis j := by
  refine eq_of_coords fun k => ?_
  by_cases h : k = j
  · subst k; simp [selectRows_apply]
  · simp [selectRows_apply,h]

theorem selectRows_single_norm (j : ℕ) (u : X) : ‖selectRows (· = j) u‖ = |u j| := by
  rw [selectRows_single,norm_smul,Real.norm_eq_abs,norm_axis,mul_one]

theorem selectRows_subsingleton {S : ℕ → Prop} (h : ∀ k m, S k → S m → k = m)
    {u : X} {B : ℝ} (hB : 0 ≤ B) (hb : ∀ k, S k → |u k| ≤ B) : ‖selectRows S u‖ ≤ B := by
  by_cases hs : ∃ k, S k
  · obtain ⟨k,hk⟩ := hs
    have he : S = (· = k) := funext fun m => propext
      ⟨fun hm => h _ _ hm hk,fun e => e.symm ▸ hk⟩
    rw [he,selectRows_single_norm]
    exact hb _ hk
  · push Not at hs
    have he : selectRows S u = 0 := eq_of_coords fun j => by simp [selectRows_apply,hs]
    rwa [he,norm_zero]

variable {p : Data} {i e : ℝ}

theorem lower_selectRows (hi : i ≤ p.h) (S : ℕ → Prop) (u : X) :
    lower p i (selectRows S u) = selectRows S (lower p i u) :=
  eq_of_coords fun j => by by_cases h : S j <;> simp [lower_coord p hi,selectRows_apply,h]

def lowerCL (hi : i ≤ p.h) : X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := lower p i
      map_add' := lower_add p hi
      map_smul' := fun c u => lower_smul hi c u }
    1 (fun u => by rw [one_mul]; exact norm_lower_le p hi u)

@[simp] theorem lowerCL_apply (hi : i ≤ p.h) (u : X) : lowerCL hi u = lower p i u := rfl

def selectedSlow (j : ℕ) (x : E) := pt 0 (x.snd j • axis j)

theorem high_selected (j : ℕ) (x : E) : HighPair j (selectedSlow j x) := by
  refine ⟨fun _ _ => rfl,fun k hk => ?_⟩
  simp [selectedSlow,hk.ne]

theorem obs_selected (hi : i ≤ p.h) (j : ℕ) (x : E) :
    obs p i (selectedSlow j x) = pt 0 (selectRows (· = j) (lower p i x.snd)) := by
  have h₀ : lower p i 0 = 0 := (lowerCL hi).map_zero
  rw [selectedSlow,obs,pt_fst,pt_snd,h₀,← selectRows_single,lower_selectRows hi]

theorem obs_selected_norm (hi : i ≤ p.h) (j : ℕ) (x : E) :
    ‖obs p i (selectedSlow j x)‖ = |lower p i x.snd j| := by
  rw [obs_selected hi,WithLp.prod_norm_eq_of_L2]
  simp [selectRows_single_norm,Real.sqrt_sq_eq_abs]


end FoldManifolds
