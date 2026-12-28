module
public import Solution.Composition.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite synthesis, orthogonality and the Bessel bound for both parities
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable (p : Data)

def fourierSum (B : ℕ → ℝ → ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (s : ℝ) :=
  ∑ j ∈ S, c j * B j s

def analysisRow (B : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (j : ℕ) :=
  integralX p (fun s => g s * B j s) / p.L

def OrthogonalRows (B : ℕ → ℝ → ℝ) (S : Finset ℕ) :=
  (∀ j ∈ S, Continuous (B j)) ∧ ∀ j ∈ S, ∀ k ∈ S,
    integralX p (fun s => B j s * B k s) = if j = k then p.L else 0

variable {p} {B : ℕ → ℝ → ℝ} {S : Finset ℕ} {g f : ℝ → ℝ}

theorem cosine_rows (hL : 0 < p.L) (S : Finset ℕ) : OrthogonalRows p (basis p) S :=
  ⟨fun j _ => continuous_basis p j,fun j _ k _ => integral_basis_mul p hL j k⟩

theorem integralX_add (hL : 0 < p.L) (hf : ContinuousOn f (spatial p))
    (hg : ContinuousOn g (spatial p)) :
    integralX p (fun s => f s + g s) = integralX p f + integralX p g :=
  intervalIntegral.integral_add (hf.intervalIntegrable_of_Icc (spatial_le p hL))
    (hg.intervalIntegrable_of_Icc (spatial_le p hL))

theorem integralX_mono (hL : 0 < p.L) (hf : ContinuousOn f (spatial p))
    (hg : ContinuousOn g (spatial p)) (h : ∀ s ∈ spatial p, f s ≤ g s) :
    integralX p f ≤ integralX p g :=
  intervalIntegral.integral_mono_on (spatial_le p hL)
    (hf.intervalIntegrable_of_Icc (spatial_le p hL))
    (hg.intervalIntegrable_of_Icc (spatial_le p hL)) h

theorem OrthogonalRows.continuous (h : OrthogonalRows p B S) (c : ℕ → ℝ) :
    Continuous (fourierSum B S c) :=
  continuous_finsetSum S fun j hj => continuous_const.mul (h.1 j hj)

theorem OrthogonalRows.integral (h : OrthogonalRows p B S) (hL : 0 < p.L)
    (c : ℕ → ℝ) (hg : ContinuousOn g (spatial p)) :
    integralX p (fun s => fourierSum B S c s * g s) =
      ∑ j ∈ S, c j * integralX p (fun s => g s * B j s) := by
  simp only [integralX,fourierSum,Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (f := fun j s => c j * B j s * g s)
    (fun j hj => (((h.1 j hj).continuousOn.const_mul (c j)).fun_mul hg).intervalIntegrable_of_Icc
      (spatial_le p hL))]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [mul_assoc,intervalIntegral.integral_const_mul,mul_comm (B j _)]

theorem OrthogonalRows.at_row (h : OrthogonalRows p B S) (hL : 0 < p.L) (c : ℕ → ℝ)
    {j : ℕ} (hj : j ∈ S) :
    integralX p (fun s => fourierSum B S c s * B j s) = c j*p.L := by
  rw [h.integral hL c (h.1 _ hj).continuousOn]
  rw [Finset.sum_eq_single_of_mem j hj]
  · rw [h.2 j hj j hj,ite_eq_left rfl]
  · intro k hk hkj
    rw [h.2 j hj k hk,ite_eq_right hkj.symm,mul_zero]

theorem OrthogonalRows.parseval (h : OrthogonalRows p B S) (hL : 0 < p.L) (c : ℕ → ℝ) :
    integralX p (fun s => fourierSum B S c s ^ 2) = (∑ j ∈ S, (c j)^2)*p.L := by
  simp only [sq]
  rw [h.integral hL c (h.continuous c).continuousOn,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj => by rw [h.at_row hL c hj,mul_assoc]

theorem OrthogonalRows.bessel (h : OrthogonalRows p B S) (hL : 0 < p.L)
    (hg : ContinuousOn g (spatial p)) :
    (∑ j ∈ S, (analysisRow p B g j)^2)*p.L ≤ integralX p (fun s => g s^2) := by
  let c := analysisRow p B g
  let u := fourierSum B S c
  have hi : integralX p (fun s => u s * g s) = integralX p (fun s => u s^2) := by
    rw [h.integral hL c hg,h.parseval hL c, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [sq,mul_assoc]
    exact congrArg (c j * ·) ((div_eq_iff hL.ne').mp rfl)
  have hc := (h.continuous c).continuousOn (s := spatial p)
  have hu := (hc.fun_mul hg).const_mul 2
  have hv := hc.fun_pow 2
  have he := integralX_mono hL (hu.fun_sub hv) (hg.fun_pow 2)
    (fun s _ => by nlinarith [sq_nonneg (u s - g s)])
  rw [integralX_sub p hL hu hv,integralX_const_mul,hi,two_mul,add_sub_cancel_right] at he
  rw [h.parseval hL c] at he
  exact he

theorem scalar_bessel (hL : 0 < p.L) (hg : ContinuousOn g (spatial p)) (S : Finset ℕ) :
    (∑ j ∈ S, scalarMode p g j ^ 2)*p.L ≤ integralX p (fun s => g s ^ 2) :=
  (cosine_rows hL S).bessel hL hg


end FoldManifolds
