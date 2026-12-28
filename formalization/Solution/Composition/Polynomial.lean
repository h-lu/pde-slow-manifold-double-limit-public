module
public import Solution.Composition.Sine
public import Solution.Scalar.Partials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite cosine inputs and their spatial derivatives
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {S T : Finset ℕ} {F : Scalar} {b C e : ℝ} {l : ℕ}
  {u v : ℕ → ℝ}

def poly (p : Data) := fourierSum (basis p)
def polyD (p : Data) (S : Finset ℕ) (u : ℕ → ℝ) :=
  fourierSum (sine p) S (fun j => -frequency p j * u j)
def pairPoly (p : Data) (S : Finset ℕ) (u v : ℕ → ℝ) (e s : ℝ) :=
  (poly p S u s,poly p S v s,e)
def pairPolyD (p : Data) (S : Finset ℕ) (u v : ℕ → ℝ) (s : ℝ) :=
  (polyD p S u s,polyD p S v s,(0:ℝ))
def evalPoly (p : Data) (S : Finset ℕ) (F : Scalar) (e : ℝ) (u v : ℕ → ℝ) :=
  F ∘ pairPoly p S u v e
def evalPolyD (p : Data) (S : Finset ℕ) (F : Scalar) (e : ℝ) (u v : ℕ → ℝ) (s : ℝ) :=
  fderiv ℝ F (pairPoly p S u v e s) (pairPolyD p S u v s)

/-- All partial polynomials are valid arguments for the reaction. -/
def ValidPolys (p : Data) (S : Finset ℕ) (u v : ℕ → ℝ) (e b : ℝ) :=
  ∀ T ⊆ S, ∀ s ∈ spatial p, pairPoly p T u v e s ∈ closedBall 0 b

def ScalarBudget (l : ℕ) (b C : ℝ) (F : Scalar) :=
  0 ≤ C ∧ ∀ x ∈ closedBall (0:BoxPoint) b, ContDiffAt ℝ ∞ F x ∧
    ∀ k ≤ l, ‖iteratedFDeriv ℝ k F x‖ ≤ C

theorem Budget.scalar {R : Reaction} (h : Budget l b C R) :
    ScalarBudget l b C R.f ∧ ScalarBudget l b C R.g :=
  ⟨⟨h.2.1.le,fun x hx => ⟨(h.2.2.1 _ hx).1, fun k hk =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (h.2.2.2 x hx k hk)⟩⟩,
    ⟨h.2.1.le,fun x hx => ⟨(h.2.2.1 _ hx).2, fun k hk =>
    (le_add_of_nonneg_left (norm_nonneg _)).trans (h.2.2.2 x hx k hk)⟩⟩⟩

theorem ScalarBudget.value (h : ScalarBudget l b C F) {x : BoxPoint} (hx : x ∈ closedBall 0 b) :
    |F x| ≤ C := by simpa [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using (h.2 x hx).2 0 (by omega)

theorem ScalarBudget.derivative (h : ScalarBudget l b C F) (hl : 1 ≤ l)
    {x : BoxPoint} (hx : x ∈ closedBall 0 b) : ‖fderiv ℝ F x‖ ≤ C := by
  rw [← norm_iteratedFDeriv_one]
  exact (h.2 _ hx).2 _ hl

theorem ScalarBudget.lipschitz (h : ScalarBudget l b C F) (hl : 1 ≤ l)
    {x y : BoxPoint} (hx : x ∈ closedBall 0 b) (hy : y ∈ closedBall 0 b) :
    |F x - F y| ≤ C * ‖x-y‖ :=
  (Real.norm_eq_abs _).symm.trans_le
    ((convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun _ hz => (h.2 _ hz).1.differentiableAt (by simp))
      (fun _ hz => h.derivative hl hz) hy hx)

theorem ValidPolys.restrict (h : ValidPolys p S u v e b) (ht : T ⊆ S) :
    ValidPolys p T u v e b := fun _ hr => h _ (hr.trans ht)

theorem ValidPolys.mem (h : ValidPolys p S u v e b) {s : ℝ} (hs : s ∈ spatial p) :
    pairPoly p S u v e s ∈ closedBall 0 b := h _ (Finset.Subset.refl _) s hs

theorem poly_deriv (p : Data) (S : Finset ℕ) (u : ℕ → ℝ) (s : ℝ) :
    HasDerivAt (poly p S u) (polyD p S u s) s := by
  refine HasDerivAt.fun_sum (A := fun j s => u j * basis p j s)
    (A' := fun j => -frequency p j * u j * sine p j s) (u := S) (fun j _ => ?_)
  convert (basis_deriv p j s).const_mul (u j) using 1
  ring

theorem pairPoly_deriv (p : Data) (S : Finset ℕ) (u v : ℕ → ℝ) (e s : ℝ) :
    HasDerivAt (pairPoly p S u v e) (pairPolyD p S u v s) s :=
  (poly_deriv p S u s).prodMk ((poly_deriv p S v s).prodMk (hasDerivAt_const s e))

theorem pairPoly_continuous (p : Data) (S : Finset ℕ) (u v : ℕ → ℝ) (e : ℝ) :
    Continuous (pairPoly p S u v e) :=
  continuous_iff_continuousAt.mpr fun s => (pairPoly_deriv p S u v e s).continuousAt

theorem polyD_continuous (p : Data) (S : Finset ℕ) (u : ℕ → ℝ) : Continuous (polyD p S u) :=
  continuous_finsetSum S fun _ _ => continuous_const.mul (continuous_sine p _)

theorem polyD_energy (hL : 0 < p.L) (S : Finset ℕ) (u : ℕ → ℝ) :
    integralX p (fun s => polyD p S u s ^ 2) = (∑ j ∈ S, μ p j * (u j)^2)*p.L := by
  let c := fun j => -frequency p j * u j
  have he : polyD p S u = fourierSum (sine p) (S.erase 0) c := by
    funext s
    exact (Finset.sum_subset (Finset.erase_subset 0 S) (f := fun j => c j * sine p j s)
      fun j hj hn => by have : j = 0 := by simpa [hj] using hn
                        simp [this]).symm
  rw [he,(sine_rows p hL S).parseval hL c]
  congr 1
  calc
    _ = ∑ j ∈ S, (c j)^2 := Finset.sum_subset (Finset.erase_subset 0 S) fun j hj hn => by
      have : j = 0 := by simpa [hj] using hn
      simp [this,c]
    _ = _ := Finset.sum_congr rfl fun j _ => by simp [c,mul_pow,μ,frequency]

theorem poly_sdiff (ht : T ⊆ S) (p : Data) (u : ℕ → ℝ) (s : ℝ) :
    poly p S u s - poly p T u s = poly p (S \ T) u s := by
  unfold poly fourierSum
  rw [sub_eq_iff_eq_add,Finset.sum_sdiff ht]


end FoldManifolds

