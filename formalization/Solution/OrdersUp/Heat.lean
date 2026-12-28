module
public import Solution.OrdersUp.Gain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Hilbert order gain for the two heat equations
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}

theorem q_pi_upper (hπ : p.L = Real.pi) (hj : 0 < j) : q p j ≤ 2*μ p j := by
  have h : (1:ℝ) ≤ μ p j := by
    rw [μ_pi p hπ]
    exact one_le_pow₀ (Nat.one_le_cast.mpr hj)
  unfold q
  linarith

theorem Heat.improve (hx : Heat a τ L U V) (ht : t ∈ Icc τ L)
    (ha : 0 < a) (hB : 0 ≤ B) (hv : ∀ r ∈ Icc τ L, |V r| ≤ B) :
    |U t| ≤ |U τ| + B/a := by
  rw [hx t ht]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
        (sub_nonneg.mpr ht.1)))
  rw [← Real.norm_eq_abs]
  refine norm_integral_decaying ha hB ?_
  rw [uIcc_of_le ht.1]
  intro r hr
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg (sub_nonneg.mpr hr.2)]
  exact mul_le_mul_of_nonneg_left (hv r ⟨hr.1,hr.2.trans ht.2⟩) (Real.exp_pos _).le

theorem Heat.gain_row (hx : Heat a τ L U V) (ht : t ∈ Icc τ L)
    (hπ : p.L = Real.pi) (ha : e*μ p j ≤ a) (he : 0 < e)
    (hv : ∀ r ∈ Icc τ L, (q p j)^d*(V r)^2 ≤ D₁) (hu : (U t)^2 ≤ D₂) :
    (q p j)^(d+2)*(U t)^2 ≤ 2*((q p j)^(d+2)*(U τ)^2+(D₂+4*D₁*e⁻¹^2)) := by
  have hq := q_pos p j
  have hD := (mul_nonneg (pow_nonneg hq.le _) (sq_nonneg _)).trans (hv t ht)
  have h₀ := (sq_nonneg _).trans hu
  by_cases hj : j = 0
  · rw [hj,q_zero,one_pow,one_mul,one_mul]
    linarith only [hu,h₀,sq_nonneg (U τ),mul_nonneg (by positivity : 0 ≤ 4*D₁) (sq_nonneg e⁻¹)]
  have hh := q_pi_upper hπ (Nat.pos_of_ne_zero hj)
  have ha' : 0 < a := by nlinarith [mul_le_mul_of_nonneg_left hh he.le]
  let D := Real.sqrt (D₁/q p j^d)
  have hs : D^2 = D₁/q p j^d := Real.sq_sqrt (by positivity)
  have hi := hx.improve ht ha' (Real.sqrt_nonneg _) (B := D) (fun r hr => by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [sq_abs,hs,le_div_iff₀ (by positivity),mul_comm]
    exact hv r hr)
  have hq' : q p j * (D/a) ≤ 2*D*e⁻¹ := by
    rw [← mul_div_assoc,← div_eq_mul_inv,div_le_div_iff₀ ha' he]
    have hD' := Real.sqrt_nonneg (D₁/q p j^d)
    nlinarith only [mul_le_mul_of_nonneg_right
      (show q p j*e ≤ 2*a by nlinarith [mul_le_mul_of_nonneg_left hh he.le]) hD']
  have hu' : q p j^(d+2)*(D/a)^2 ≤ 4*D₁*e⁻¹^2 := by
    rw [pow_add,mul_assoc,← mul_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold D; positivity) hq' 2)
      (by positivity : 0 ≤ q p j^d)).trans_eq ?_
    rw [mul_pow,mul_pow,hs]
    field_simp
    ring
  have hs' : U t^2 ≤ 2*(U τ^2+(D/a)^2) := by
    have hm := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at hm
    nlinarith only [hm,sq_abs (U τ),sq_nonneg (|U τ|-D/a)]
  linarith only [hu',h₀,mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ q p j^(d+2))]


theorem Evolution.up (h : Evolution p n e τ L Y F) (hπ : p.L = Real.pi)
    (he : e ∈ Ioc 0 1) (h₀ : UpPair p (d+1) D₀ (Y τ))
    (hF : ∀ r ∈ Icc τ L, UpPair p d D₁ (F r)) (ht : t ∈ Icc τ L) (hb : ‖Y t‖^2 ≤ D₂) :
    UpPair p (d+1) (2*(D₀+(D₂+4*D₁*e⁻¹^2)*weightSum p)) (Y t) := by
  have hd := (hF t ht).fast.nn
  have hD := (sq_nonneg _).trans hb
  have hL : 0 < p.L := hπ.symm ▸ Real.pi_pos
  constructor
  · refine rise_gain hL h₀.fast (by positivity) fun j =>
      (h.2.2.2.2 j).1.gain_row ht hπ (mul_le_of_le_one_left (μ_nonneg p j) he.2) he.1
        (fun s hs => (hF _ hs).fast.row j) ?_
    exact (sq_le_sq.mpr ((coord_le _ _).trans
      ((WithLp.norm_fst_le _ _).trans (le_abs_self _)))).trans hb
  · refine rise_gain hL h₀.slow (by positivity) fun j =>
      (h.2.2.2.2 j).2.gain_row ht hπ le_rfl he.1 (fun s hs => (hF _ hs).slow.row j) ?_
    exact (sq_le_sq.mpr ((coord_le _ _).trans
      ((WithLp.norm_snd_le _ _).trans (le_abs_self _)))).trans hb


end FoldManifolds
