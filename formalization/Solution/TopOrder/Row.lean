module
public import Solution.Inlet.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact recovery of a single high coordinate from the mixed prescription
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}

theorem omitted_mode (p : Data) (hj : 0 < j) (k : ℕ) :
    ext (omitted p j) k = if k = j then p.r/4 else 0 := by
  rw [omitted,ext_apply]
  by_cases hk : k = 0
  · subst k; simp [hj.ne]
  by_cases he : k = j
  · subst k; simp [hj.ne']
  have hi : k-1 ≠ j-1 := by omega
  simp [hk,hi,he]

theorem omitted_low (p : Data) (hj : J p e ≤ j) : low p e (omitted p j) = 0 := by
  have hp := (J_pos p e).trans_le hj
  have hi : P (J p e) (ext (omitted p j)) = 0 := by
    refine eq_of_coords (fun k => ?_)
    rw [P_apply,omitted_mode p hp]
    by_cases hk : k = j
    · subst k
      rw [ite_eq_right (show ¬keeps (J p e) j by
        have := J_pos p e; unfold keeps pde; omega)]
      rfl
    simp [hk]
  rw [low,clip,hi,tail_zero]

theorem Prescription.single_row (h : Prescription p pde e m₀ (par t (omitted p j)))
    (h₀ : Prescription p pde e m₀ (par t 0)) (hj : J p e ≤ j) :
    (m₀.ψ (par t (omitted p j))).snd j = (m₀.ψ (par t 0)).snd j + p.r/4 := by
  have hp := (J_pos p e).trans_le hj
  let x := par t (omitted p j)
  have hv (i) : high p e x.snd i = if i = j then p.r/4 else 0 := by
    rw [high,show x.snd = omitted p j from rfl,omitted_low p hj,sub_zero,omitted_mode p hp]
  have hi (i) (hi : i ≠ j) : m₀.inc x i = 0 := by
    have hh := h.increments i
    split at hh
    · exact hh.2.2 (by rw [hv,ite_eq_right hi])
    exact hh
  have hh := h.increments j
  rw [ite_eq_left (show J p e ≤ j ∧ keeps pde j from ⟨hj,Or.inl rfl⟩)] at hh
  have hrow : (m₀.inc x j t).snd j = p.r/4 := hh.1.1.trans ((hv _).trans (ite_eq_left rfl))
  have hz := h.sum
  change m₀.ψ x - meanPath p e t =
      atObservation t (high p e x.snd) (m₀.start (low p e x.snd)) (m₀.inc x) at hz
  rw [atObservation,tsum_eq_single j (fun i hi' => by
    simp only [FoldManifolds.centered,hi i hi',Pi.zero_apply,hv,ite_eq_right hi',zero_smul]
    exact sub_self (0:E))] at hz
  rw [show low p e x.snd = 0 from omitted_low p hj] at hz
  have hg := congrArg (fun y : E => y.snd j) hz
  simp only [FoldManifolds.centered,WithLp.sub_snd,WithLp.add_snd,pt_snd,lp.coeFn_add,Pi.add_apply,
    lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply,ite_true,
    hv,hrow] at hg
  rw [h₀.zero,WithLp.add_snd,lp.coeFn_add,Pi.add_apply]
  change (m₀.ψ x).snd j = _
  linarith only [hg]

theorem growing_row (p : Data) (hL : 0 < p.L) (hr : 0 < r) (D : ℝ) (n : ℕ) :
    ∃ j ≥ n, D < FoldManifolds.q p j*r := by
  have hh := μ_pos p hL Nat.one_pos
  obtain ⟨j,hj⟩ := exists_nat_gt (D/(μ p 1*r))
  let k := max (max j 1) n
  have hj' : (j:ℝ) ≤ k := Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_left _ _))
  have hk : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨k,le_max_right _ _,((div_lt_iff₀ (mul_pos hh hr)).mp (hj.trans_le hj')).trans_le ?_⟩
  rw [FoldManifolds.q,μ_eq_mul_sq p k,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (by nlinarith : (k:ℝ) ≤ (k:ℝ)^2) hh.le).trans (le_add_of_nonneg_left zero_le_one)) hr.le

end FoldManifolds
