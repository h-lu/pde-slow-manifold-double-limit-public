module
public import Solution.Pairs.Mass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first nonzero elliptic coefficient and the cost of changing one input
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}

theorem quadratic_control (h : c ≠ 0 ∨ b ≠ 0 ∨ a ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in 𝓝 (0:ℝ),
      x^2 + |x| *|b+a*x| ≤ K*|c+2*b*x+a*x^2| := by
  by_cases hc : c ≠ 0
  · refine ⟨1,zero_lt_one,?_⟩
    have h₀ : Continuous fun x : ℝ => x^2+|x| *|b+a*x| := by fun_prop
    have h₁ : Continuous fun x : ℝ => 1*|c+2*b*x+a*x^2| := by fun_prop
    exact (h₀.continuousAt.eventually_lt h₁.continuousAt
      (by simpa using abs_pos.mpr hc)).mono fun _ hx => hx.le
  simp only [ne_eq,not_not] at hc
  subst c
  by_cases hb : b ≠ 0
  · have h₀ : Continuous fun x : ℝ => |x|+|b+a*x| := by fun_prop
    have h₁ : Continuous fun x : ℝ => |2*b+a*x| := by fun_prop
    refine ⟨1,zero_lt_one,?_⟩
    have hb' : |(0:ℝ)|+|b+a*0| < |2*b+a*0| := by
      simp only [abs_zero,mul_zero,add_zero,zero_add,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [abs_pos.mpr hb]
    filter_upwards [h₀.continuousAt.eventually_lt h₁.continuousAt hb'] with x hx
    rw [one_mul,show 0+2*b*x+a*x^2 = x*(2*b+a*x) by ring,abs_mul]
    simpa only [mul_add,← sq,sq_abs] using mul_le_mul_of_nonneg_left hx.le (abs_nonneg x)
  simp only [ne_eq,not_not] at hb
  subst b
  have ha : a ≠ 0 := by simpa using h
  refine ⟨(1+|a|)/|a|,by have := abs_pos.mpr ha; positivity,Eventually.of_forall fun x => ?_⟩
  simp only [zero_add,mul_zero,zero_mul,abs_mul,abs_pow]
  have hv := abs_pos.mpr ha
  apply le_of_eq
  rw [← sq_abs x]
  field_simp

theorem frequency_limit (hL : 0 < p.L) : Tendsto (μ p) atTop atTop := by
  have hh := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_const (μ_pos p hL Nat.one_pos)
  exact hh.congr fun j => (μ_eq_mul_sq p j).symm

theorem slope_limit (hL : 0 < p.L) : Tendsto (rootSlope p) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-pb p) (frequency_limit hL))

structure EllipticScale (p : Data) (j : ℕ) (K : ℝ) : Prop where
  floor : spacing j^4 ≤ K*|ellipticPair p j j|
  neighbor : ∀ i, Neighbors i j →
    |ellipticPair p i j-ellipticPair p j j| ≤ K*spacing j*|ellipticPair p j j|

namespace Sections
variable (hs : Sections p)
include hs

theorem root_relative (h : Neighbors i j) :
    |rootSlope p i-rootSlope p j| ≤ 16*spacing j*|rootSlope p j| := by
  have hb := hs.2.2.2.2.1
  have hi := sub_pos.mpr (hb.trans_le (μ_nonneg p i))
  have hj := sub_pos.mpr (hb.trans_le (μ_nonneg p j))
  rw [show rootSlope p i-rootSlope p j = (μ p j-μ p i)*rootSlope p j/(μ p i-pb p)
    by unfold rootSlope; field_simp; ring,abs_div,abs_of_pos hi,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (μ_mono p h.below)),div_le_iff₀ hi]
  have hu := (h.upper p).trans (mul_le_mul_of_nonneg_left (h.lower p)
    (by have := h.spacing_pos; positivity))
  linarith only [mul_le_mul_of_nonneg_right hu (abs_nonneg (rootSlope p j)),
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h.spacing_pos.le (abs_nonneg (rootSlope p j))) hb.le]

theorem root_spacing (hj : 0 < j) :
    spacing j ^ 2 ≤ ((μ p 1-pb p)/|qb p|)*|rootSlope p j| := by
  have hd := hs.2.2.2.2.1
  have h₁ := abs_pos.mpr hs.2.2.2.2.2.1.ne
  have h₂ := sub_pos.mpr (hd.trans_le (μ_nonneg p j))
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj₀ : 0 < (j:ℝ) := by linarith
  rw [rootSlope,abs_div,abs_of_pos h₂,spacing]
  field_simp
  rw [μ_eq_mul_sq p j]
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (one_le_pow₀ hj' (n := 2))) hd.le]

theorem elliptic_scale (hL : 0 < p.L) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, EllipticScale p j K := by
  let a := second p.R.f (entryPoint p) eU eU
  let b := second p.R.f (entryPoint p) eU eV
  let c := second p.R.f (entryPoint p) eV eV
  let d := (μ p 1-pb p)/|qb p|
  obtain ⟨K,hK,h⟩ := quadratic_control (a := a) (b := b) (c := c) hs.entry_hessian
  refine ⟨(16+d^2)*K,by positivity,?_⟩
  filter_upwards [(slope_limit hL).eventually h,eventually_gt_atTop 0] with j hj hp
  let x := rootSlope p j
  have he : ellipticPair p j j = c+2*b*x+a*x^2 := by
    rw [ellipticPair,hessian_expand hs.entry_smooth]
    unfold a b c x; ring
  change x^2+|x| *|b+a*x| ≤ K*|c+2*b*x+a*x^2| at hj
  rw [← he] at hj
  constructor
  · have hx : x^2 ≤ K*|ellipticPair p j j| :=
      (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans hj
    have hd : spacing j^2 ≤ d*|x| := hs.root_spacing hp
    have hi := pow_le_pow_left₀ (sq_nonneg _) hd 2
    rw [mul_pow,sq_abs] at hi
    linarith only [hi,mul_le_mul_of_nonneg_left hx (sq_nonneg d),
      mul_nonneg hK.le (abs_nonneg (ellipticPair p j j))]
  intro i hi
  have he' : ellipticPair p i j-ellipticPair p j j = (rootSlope p i-x)*(b+a*x) := by
    rw [ellipticPair,ellipticPair,hessian_expand hs.entry_smooth,hessian_expand hs.entry_smooth]
    unfold a b x; ring
  have hz := hi.spacing_pos
  rw [he',abs_mul]
  have hx : |x| *|b+a*x| ≤ K*|ellipticPair p j j| := (le_add_of_nonneg_left (sq_nonneg _)).trans hj
  have hd : |rootSlope p i-x| ≤ 16*spacing j*|x| := hs.root_relative hi
  linarith only [mul_le_mul_of_nonneg_right hd (abs_nonneg (b+a*x)),
    mul_le_mul_of_nonneg_left hx hz.le,
    show 0 ≤ d^2*K*spacing j*|ellipticPair p j j| by positivity]

end Sections

end FoldManifolds
