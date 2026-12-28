module
public import Solution.Variation.Feedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Improved shifted forcing at a near-resonant row
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e τ t i K b C M H D A B U V a : ℝ} {n l j k : ℕ}
  {x y w : E} {z : ℝ × E}

def remoteFactor (p : Data) (e : ℝ) :=
  48 * (4:ℝ)^(p.h/2) * (μ p 1*e/2)^(-p.h/2)

def sourceSize (p : Data) (l : ℕ) (b C M : ℝ) (w : E) :=
  min (2*fullLip p l b C) (jacLip p l b C M*‖w‖)

def fastSize (p : Data) (l : ℕ) (b C M e : ℝ) (j : ℕ) (w : E) :=
  min (2*fullLip p l b C) (jacLip p l b C M*‖w-selectedSlow j w‖ +
    remoteFactor p e*rowDecay p j*shiftRemote p l b C M*‖w‖)

theorem remoteFactor_nn (p : Data) (he : 0 < e) : 0 ≤ remoteFactor p e := by
  have := μ_nonneg p 1
  unfold remoteFactor; positivity

theorem remoteScale_decay (hh : 1/2 < p.h) (hL : 0 < p.L) (he : 0 < e) (hj : 0 < j)
    (hk : CloseFast p e j k) : remoteScale p k ≤ remoteFactor p e * rowDecay p j := by
  unfold remoteScale remoteFactor
  rw [mul_assoc _ ((μ p 1*e/2)^(-p.h/2))]
  exact mul_le_mul_of_nonneg_left (hk.q_decay hh hL he hj) (by positivity)

theorem fullLip_nn (p : Data) (l : ℕ) (b C : ℝ) : 0 ≤ fullLip p l b C := by
  have := cutConstant_nonneg p.χ
  exact mul_nonneg (compositionLip_nonneg _ _ _ _) (by positivity)

theorem ForceJets.shiftRemote_nn (h : ForceJets p l K b C M) : 0 ≤ shiftRemote p l b C M := by
  have := cutConstant_nonneg p.χ
  exact add_nonneg h.jacRemote_nn (by unfold compositionBound; positivity)

theorem norm_selected_le (j : ℕ) (w : E) : ‖selectedSlow j w‖ ≤ ‖w‖ := by
  rw [norm_selected]
  exact (coord_le _ _).trans (WithLp.norm_snd_le _ _)

namespace ForceJets
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
  (he' : e ≤ 1/16) (hj : 0 < j) (ht : t ∈ stepInterval p e)
  (hi : i ∈ Icc (-p.h) p.h)
include h he he' ht hi

theorem rough_shift (x w : E) (z : ℝ × E) (n : ℕ) :
    RowBounds p e i (2*fullLip p l b C*orderSize p i z)
      (rhsJac p n e t (x+w) z - rhsJac p n e t x z) := by
  have h₁ := h.full he ht (by linarith) hi n (x+w) z
  have h₂ := h.full he ht (by linarith) hi n x z
  unfold RowBounds
  rw [fast_sub,slow_sub,lower_sub p hi.2,lower_sub p hi.2]
  constructor
  · exact (norm_sub_le _ _).trans ((add_le_add h₁.1 h₂.1).trans_eq (by ring))
  · exact (norm_sub_le _ _).trans ((add_le_add h₁.2 h₂.2).trans_eq (by ring))

include hj

theorem fast_shift (hk : CloseFast p e j k) (x w : E) (z : ℝ × E) (n : ℕ) :
    |lower p i (rhsJac p n e t (x+w) z - rhsJac p n e t x z).fst k| ≤
      fastSize p l b C M e j w * orderSize p i z := by
  have ho := orderSize_nn p i z
  rw [fastSize,min_mul_of_nonneg _ _ ho]
  refine le_min ((coord_le _ _).trans (h.rough_shift he he' ht hi x w z n).1) ?_
  let a := x + selectedSlow j w
  have hv : HighPair j (a-x) := by
    rw [show a-x = selectedSlow j w by unfold a; abel]
    exact high_selected j w
  have h₁ := (coord_le _ k).trans (h.shift he ht (by linarith) hi n (x+w) a z).1
  have h₂ := h.shifted_remote he ht (by linarith) hi (hk.remote h.length ⟨he.1,he'⟩ hj) hv z n
  rw [show x+w-a = w-selectedSlow j w by unfold a; abel] at h₁
  rw [show a-x = selectedSlow j w by unfold a; abel] at h₂
  have h₃ := h.shiftRemote_nn
  have h₄ := remoteFactor_nn p he.1
  have h₅ := rowDecay_pos p hj
  rw [← sub_add_sub_cancel _ (rhsJac p n e t a z) (rhsJac p n e t x z),
    WithLp.add_fst,lower_add p hi.2,lp.coeFn_add,Pi.add_apply,add_mul]
  refine (abs_add_le _ _).trans (add_le_add h₁ (h₂.trans ?_))
  gcongr
  · exact remoteScale_decay h.order h.length he.1 hj hk
  · exact norm_selected_le j w

theorem shift_rows (n : ℕ) (x w : E) (z : ℝ × E) :
    ShiftRows p e j (sourceSize p l b C M w * orderSize p i z)
      (fastSize p l b C M e j w * orderSize p i z)
      (obs p i (rhsJac p n e t (x+w) z - rhsJac p n e t x z)) := by
  have hr := h.rough_shift he he' ht hi x w z n
  have hf := h.shift he ht (by linarith) hi n (x+w) x z
  rw [add_sub_cancel_left] at hf
  have hb : RowBounds p e i (sourceSize p l b C M w * orderSize p i z)
      (rhsJac p n e t (x+w) z - rhsJac p n e t x z) := by
    rw [sourceSize,min_mul_of_nonneg _ _ (orderSize_nn _ _ _)]
    refine ⟨le_min hr.1 hf.1,?_⟩
    rw [mul_min_of_nonneg _ _ he.1.le]
    exact le_min hr.2 hf.2
  exact ⟨hb.total (by linarith),hb.2,fun _ hk => h.fast_shift he he' hj ht hi hk x w z n⟩

end ForceJets


/-- The same bounds apply to the double difference of two nonlinear steps. -/
theorem ForceJets.exchange_rows (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (he' : e ≤ 1/16) (hj : 0 < j) (ht : t ∈ stepInterval p e)
    (hi : i ∈ Icc (-p.h) p.h) (n : ℕ) (x y w : E) :
    ShiftRows p e j (sourceSize p l b C M w * ‖obs p i (x-y)‖)
      (fastSize p l b C M e j w * ‖obs p i (x-y)‖)
      (obs p i ((cutForce p n e t (x+w) - cutForce p n e t x) -
        (cutForce p n e t (y+w) - cutForce p n e t y))) := by
  let u := fun r : ℝ => y+r • (x-y)
  let F := fun r => obs p i (cutForce p n e t (u r+w) - cutForce p n e t (u r))
  let G := fun r => obs p i (rhsJac p n e t (u r+w) (0,x-y) - rhsJac p n e t (u r) (0,x-y))
  have hd (r) : HasDerivAt F (G r) r := by
    have ha : HasDerivAt u (x-y) r := by
      simpa only [one_smul] using ((hasDerivAt_id' r).smul_const (x-y)).const_add y
    have hh {v : ℝ → E} (hv : HasDerivAt v (x-y) r) :
        HasDerivAt (fun s => cutForce p n e t (v s)) (rhsJac p n e t (v r) (0,x-y)) r := by
      have h₀ : HasFDerivAt (rhsMap p n e) (rhsJac p n e t (v r)) (t,v r) :=
        ((h.rhs_smooth he ht n (v r)).differentiableAt one_ne_zero).hasFDerivAt
      exact h₀.comp_hasDerivAt r ((hasDerivAt_const r t).prodMk hv)
    exact (obsCL hi.2).hasFDerivAt.comp_hasDerivAt r ((hh (ha.add_const w)).sub (hh ha))
  have h₁ (r) := h.shift_rows he he' hj ht hi n (u r) w (0,x-y)
  simp only [orderSize,abs_zero,zero_add] at h₁
  have h₂ := ShiftRows.average hd h₁
  simp only [F,u,one_smul,add_sub_cancel,zero_smul,add_zero] at h₂
  rwa [← obs_sub p hi.2] at h₂


end FoldManifolds
