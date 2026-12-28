module
public import Solution.Budgeted.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted stability of the linearized mixed problem with variable boundary values
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {ι : Type} {φ : Filter ι} {p : Data} {e t : ℝ} {A B : ι → Path}
  {Y Z : Path} {s : ι → ℝ}
variable {l n j : ℕ} {K b C M H N δ τ : ℝ} {r : ι → ℕ} {x y : E} {u : ι → E}
variable {U V G G' : ι → Path} {P F : Path} {a R ε : ℝ}

theorem selectedFast_smul (k : ℕ) (a : ℝ) (x : E) :
    selectedFast k (a • x) = a • selectedFast k x := by
  rw [selectedFast,selectedFast,WithLp.smul_fst,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,smul_smul]

theorem BandFeedback.tilted (h : BandFeedback p e j K R N Y F) :
    BandFeedback p e j K R N (tilting p e 0 j Y) (tilting p e 0 j F) := by
  refine ⟨fun t ht => ?_,fun t ht => ?_,fun k hk => ?_⟩
  · rw [tilting,tilting,norm_smul,norm_smul,mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (h.total _ ht) (norm_nonneg _)
  · rw [tilting,tilting,WithLp.smul_snd,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      abs_mul,norm_smul,Real.norm_eq_abs,mul_left_comm (e*K)]
    exact mul_le_mul_of_nonneg_left (h.slow _ ht) (abs_nonneg _)
  obtain ⟨f,hf,hh⟩ := h.fast _ hk
  refine ⟨f,hf,fun t ht => ?_⟩
  simp only [tilting,WithLp.smul_fst,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    selectedFast_smul,selectedSlow_smul,← smul_sub,norm_smul,Real.norm_eq_abs]
  rw [mul_left_comm (f t),← mul_sub,abs_mul,mul_left_comm K,mul_left_comm (R*_),← mul_add]
  exact mul_le_mul_of_nonneg_left (hh _ ht) (abs_nonneg _)

theorem BandGate.forced_bound (g : BandGate p e j K R H N)
    (hτ : τ ∈ stepInterval p e) (hc : Continuous F)
    (hr : EqOn Y (mixedInverse p e τ j a F) (stepInterval p e))
    (hs : BandFeedback p e j K R N Y (F-Z))
    (hε : 0 ≤ ε) (ha : |a| ≤ ε) (hz : ∀ t ∈ stepInterval p e, ‖Z t‖ ≤ ε)
    (ht : t ∈ stepInterval p e) :
    ‖Y t‖ ≤ N^4*(1+(rowDecay p j)⁻¹)*ε := by
  let L := (1+(rowDecay p j)⁻¹)*ε
  have hb := rowDecay_pos p g.row
  have hn := g.pos
  have hl : ε ≤ L := le_mul_of_one_le_left hε (le_add_of_nonneg_right (by positivity))
  have hl' : ε ≤ rowDecay p j*L := by
    unfold L
    rw [← mul_assoc,mul_add,mul_inv_cancel₀ hb.ne',mul_one]
    exact le_mul_of_one_le_left hε (le_add_of_nonneg_left hb.le)
  have h₀ : timeSpan p e * ε ≤ N^12*(rowDecay p j*L) :=
    mul_le_mul (g.span_le.trans (g.raise (by decide))) hl' hε (by positivity)
  obtain ⟨_,_,hd⟩ := (hs.replace_path hr).drive g hτ hc rfl (hε.trans hl) le_rfl
    (by rw [add_zero]; exact ha.trans (hl.trans
      (le_mul_of_one_le_left (hε.trans hl) (one_le_pow₀ g.one))))
    ((Charge.uniform hε hz).mono (hl.trans
      (le_mul_of_one_le_left (hε.trans hl) (one_le_pow₀ g.one))) h₀ (by rwa [zero_add]))
  rw [hr ht,mul_assoc]
  exact hd.uniform g ht

end FoldManifolds

