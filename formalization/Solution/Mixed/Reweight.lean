module
public import Solution.Mixed.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact change of rate in both directions, with arbitrary off-interval extensions
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n j : ℕ} {e l u τ t k a : ℝ} {f g x y : ℝ → ℝ}

theorem Heat.congr (h : Heat k l u x f) (hx : EqOn x y (Icc l u))
    (hf : EqOn f g (Icc l u)) : Heat k l u y g := by
  intro t ht
  have hl := left_mem_Icc.mpr (ht.1.trans ht.2)
  rw [← hx ht,← hx hl,h _ ht]
  congr 1
  exact intervalIntegral.integral_congr fun r hr => congrArg (_ * ·)
    (hf (uIcc_subset_Icc hl ht hr))

theorem weighted_heat_iff (hx : ContinuousOn x (Icc l u)) (hf : ContinuousOn f (Icc l u))
    (a τ k : ℝ) : Heat (k-a) l u (fun r => Real.exp (a*(r-τ))*x r)
      (fun r => Real.exp (a*(r-τ))*f r) ↔ Heat k l u x f := by
  refine ⟨fun h => ?_,fun h => h.reweight hx hf⟩
  have hc : Continuous (fun r => Real.exp (a*(r-τ))) := by fun_prop
  have hu := h.reweight (a := -a) (τ := τ) (hc.continuousOn.fun_mul hx) (hc.continuousOn.fun_mul hf)
  rw [sub_neg_eq_add,sub_add_cancel] at hu
  apply hu.congr <;> intro t _ <;> dsimp only <;>
    rw [← mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_mul]

theorem response_iff_heat (hτ : τ ∈ Icc l u) (hf : ContinuousOn f (Icc l u)) (z : ℝ) :
    (∀ r ∈ Icc l u, x r = response k τ z f r) ↔ x τ = z ∧ Heat k l u x f := by
  constructor
  · intro h
    have he := (h _ hτ).trans (response_initial _ _ _ _)
    exact ⟨he,heat_of_response hτ hf (fun _ ht => he.symm ▸ h _ ht)⟩
  · rintro ⟨he,h⟩ r hr
    rw [← he]
    exact h.between hf hτ hr

theorem edge_eq (k a l u : ℝ) :
    edge l u (k-a) = if a ≤ k then l else u := by simp [edge,sub_nonneg]

theorem fluc.sub {x y : E} (hx : fluc n x) (hy : fluc n y) : fluc n (x-y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [fast_sub,P_sub,hx.1.1,hy.1.1]
  · rw [slow_sub,P_sub,hx.1.2,hy.1.2]
  · change bMean x - bMean y = 0
    rw [hx.2,hy.2,sub_zero]

theorem fluc.smul {x : E} (hx : fluc n x) (c : ℝ) : fluc n (c • x) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · change projectionCL n (c • x.fst) = c • x.fst
    rw [map_smul,projectionCL_apply,hx.1.1]
  · change projectionCL n (c • x.snd) = c • x.snd
    rw [map_smul,projectionCL_apply,hx.1.2]
  · change c * bMean x = 0
    rw [hx.2,mul_zero]

def tilting (p : Data) (e τ : ℝ) (j : ℕ) (Y : Path) : Path :=
  fun t => tilt p e τ j t • Y t

def untilting (p : Data) (e τ : ℝ) (j : ℕ) (Y : Path) : Path :=
  fun t => (tilt p e τ j t)⁻¹ • Y t

@[simp] theorem tilting_untilting (p : Data) (e τ : ℝ) (j : ℕ) (Y : Path) :
    tilting p e τ j (untilting p e τ j Y) = Y :=
  funext fun _ => smul_inv_smul₀ (tilt_pos _ _ _ _ _).ne' _

@[simp] theorem untilting_tilting (p : Data) (e τ : ℝ) (j : ℕ) (Y : Path) :
    untilting p e τ j (tilting p e τ j Y) = Y :=
  funext fun _ => inv_smul_smul₀ (tilt_pos _ _ _ _ _).ne' _

theorem tilting_continuous (p : Data) (e τ : ℝ) (j : ℕ) {Y : Path} (h : ContinuousOn Y (Icc l u)) :
    ContinuousOn (tilting p e τ j Y) (Icc l u) :=
  (tilt_continuous p e τ j).continuousOn.smul h

theorem untilting_continuous (p : Data) (e τ : ℝ) (j : ℕ) {Y : Path} (h : Continuous Y) :
    Continuous (untilting p e τ j Y) :=
  ((tilt_continuous p e τ j).inv₀ (fun _ => (tilt_pos p e τ j _).ne')).smul h


end FoldManifolds

