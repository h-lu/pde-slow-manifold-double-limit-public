module
public import Solution.Continuation.Slow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summable response columns with the given diagonal bound
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e τ t L R H D A B M N b x : ℝ} {j k : ℕ} {F X₀ : Path}
variable {af as₀ : ℝ → ℝ}

namespace BandDrive

variable (h : BandDrive p e j L R D τ x M N F X₀ af as₀)
  (g : BandGate p e j L R H D) 
include h g

theorem plus : D^4*M + M ≤ D^5*M := by
  have ha := g.pow_mono h.nonneg (show 0 ≤ 4 by decide)
  rw [pow_zero,one_mul] at ha
  exact (show D^4*M+M ≤ 2*(D^4*M) by linarith).trans
    (g.pow_budget (by norm_num) h.nonneg 4)

theorem allowance {n : ℕ} (hn : n ≤ 31) :
    D^n * (rowDecay p j*(D^4*M+M)) ≤ D^36*M*rowDecay p j := by
  have hd := g.pos
  rw [mul_left_comm,mul_comm (D^36*M)]
  apply mul_le_mul_of_nonneg_left _ (rowDecay_pos p g.row).le
  refine (mul_le_mul_of_nonneg_left (h.plus g) (by positivity : 0 ≤ D^n)).trans ?_
  rw [← mul_assoc,← pow_add]
  exact g.pow_mono h.nonneg (by omega)

theorem offRows (ht : t ∈ stepInterval p e) :
    OffRows p e j (D^36*M) 0 (X₀ t) := by
  have hm := h.nonneg
  have hd := g.pos
  have ha : 0 ≤ D^4*M := by positivity
  have hp := h.packets g ha (fun _ => h.uniform g) ht
  have hl : D^14*(D^4*M+M) ≤ D^36*M := by
    refine (mul_le_mul_of_nonneg_left (h.plus g) (by positivity : 0 ≤ D^14)).trans ?_
    rw [← mul_assoc,← pow_add]
    exact g.pow_mono hm (by decide)
  refine ⟨?_,hp.1.mono g.ep.le hl,hp.2.mono g.ep.le hl⟩
  rw [add_zero]
  exact (h.near g ha (fun _ => h.uniform g) ht).trans (h.allowance g (by decide))

theorem principal (ht : t ∈ stepInterval p e) :
    |(X₀ t).snd j| ≤ 2*H*(|x|+N)+D^36*M*rowDecay p j := by
  have hd := g.pos
  have hm := h.nonneg
  exact (h.distinguished g (by positivity) (fun _ => h.uniform g) ht).trans
    (add_le_add le_rfl (h.allowance g (by decide)))

end BandDrive

theorem BandDrive.column {a d : ℝ}
    (h : BandDrive p e j L R D τ x M (N*d*M) F X₀ af as₀)
    (g : BandGate p e j L R H D) (ha : |x| ≤ a) (hd : 0 ≤ d) (hn : 0 ≤ N)
    (ht : t ∈ stepInterval p e) :
    ResponseColumn p e j (D^36) (2*H*(1+N)) M a d 0 (X₀ t) := by
  have hh := zero_le_one.trans g.H_one
  have hp := h.nonneg
  have ha' := (abs_nonneg x).trans ha
  constructor
  · rw [mul_zero]
    exact h.offRows g ht
  · rw [mul_zero,add_zero]
    refine (h.principal g ht).trans (add_le_add ?_ le_rfl)
    rw [mul_assoc (2*H)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [ha,mul_nonneg hn ha',mul_nonneg hd hp]

end FoldManifolds

