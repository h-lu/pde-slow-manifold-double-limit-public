module
public import Solution.History.VariationalDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weight-by-weight regularity of the linear solution with uniform constants
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V}
  {p : Data} {L σ α B M N R : ℝ} {k : ℕ} {x z : V} {b : Phase}
  {u g : V → History} {A : V → ℝ → Phase →L[ℝ] Phase}
  {dA : V → ℝ → V →L[ℝ] Phase →L[ℝ] Phase} {dg : V → ℝ → V →L[ℝ] Phase}

def variationScale (σ L M : ℝ) : ℕ → ℝ
  | 0 =>
    let C := linearCost σ L 1 1
    C + linearCost σ L 0 (M*C+1)
  | k+1 =>
    let C := variationScale σ L M k
    C + C*(2^(k+1)*M*C+1)

theorem variationScale_nonneg (hσ : 0 < σ) (hl : L < σ) (hm : 0 ≤ M) (k : ℕ) :
    0 ≤ variationScale σ L M k := by
  induction k with
  | zero =>
    have hh := linearCost_nonneg hσ hl zero_le_one zero_le_one
    exact add_nonneg hh (linearCost_nonneg hσ hl le_rfl
      (add_nonneg (mul_nonneg hm hh) zero_le_one))
  | succ k ih => rw [variationScale]; positivity

theorem variation_lip (hw : WeightRange p σ α 0) (hl : L < σ)
    (ha : ∀ x ∈ S, HistBound 0 L (A x)) (hA : HistJet S σ 0 0 M A)
    (hg : HistJet S σ 0 α N g) (hb : ‖b‖ ≤ N)
    (he : ∀ x ∈ S, Variation p α (A x) b (g x) (u x)) :
    HistJet S σ 0 α (variationScale σ L M 0 * N) u := by
  let C := linearCost σ L 1 1
  let R := linearCost σ L 0 (M*C+1)
  have hn := hg.nn
  have hm := hA.nn
  have hc : 0 ≤ C := linearCost_nonneg hw.pos hl zero_le_one zero_le_one
  have hr : 0 ≤ R := linearCost_nonneg hw.pos hl le_rfl (by positivity)
  have hu (x) (hx : x ∈ S) : HistBound α (C*N) (u x) := by
    unfold C
    rw [← linearCost_mul,one_mul]
    exact (he x hx).bound hw.toWeightGap hl (ha x hx) hb (hg.base hx)
  change HistLip S σ α ((C+R)*N) u
  refine ⟨by positivity,fun x hx => (hu _ hx).mono le_rfl
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr) hn),fun x hx z hz => ?_⟩
  have hh := ((he z hz).diff hw.alpha_lt (he x hx)).mono (le_add_of_nonneg_right hw.pos.le)
  rw [sub_self] at hh
  have hd := (hA.diff hx hz).apply (hu z hz)
  rw [zero_add,add_comm σ] at hd
  have ht := hh.bound hw.step hl (ha _ hx) norm_zero.le (hd.add (hg.diff hx hz))
  rw [show M*‖z-x‖*(C*N)+N*‖z-x‖ = (M*C+1)*(N*‖z-x‖) by ring,
    ← zero_mul (N*‖z-x‖),linearCost_mul] at ht
  rw [mul_assoc]
  exact ht.mono le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (by positivity))

theorem variation_jet (ho : IsOpen S) (hc : Convex ℝ S) (hw : WeightRange p σ α k)
    (hl : L < σ) (ha : ∀ x ∈ S, HistBound 0 L (A x)) (hA : HistJet S σ k 0 M A)
    (hg : HistJet S σ k α N g) (hb : ‖b‖ ≤ N)
    (he : ∀ x ∈ S, Variation p α (A x) b (g x) (u x)) :
    HistJet S σ k α (variationScale σ L M k * N) u := by
  induction k generalizing α N b g u with
  | zero => exact variation_lip hw hl ha hA hg hb he
  | succ k ih =>
    let C := variationScale σ L M k
    have h₀ : 0 ≤ C := variationScale_nonneg hw.pos hl hA.nn k
    have hm := hA.nn
    have hn := hg.nn
    have hu := ih hw.trim hA.weaken hg.weaken hb he
    have hA' := hA.weaken
    obtain ⟨hAl,dA,h₁,hda⟩ := hA
    obtain ⟨hgl,dg,h₂,hdg⟩ := hg
    have hd (x) (hx : x ∈ S) :=
      variation_derivative ho hc hx hw hl (ha _ hx) he hAl hgl hu h₁ h₂ hda hdg
    have hj (d : V) := variationInput_bound hda hdg hu d
    have hi (d : V) := ih hw.shift hA' (hj d)
      (show ‖(0:Phase)‖ ≤ _ by rw [norm_zero]; exact (hj d).nn) (fun x hx => (hd x hx).2 d)
    change HistJet S σ (k+1) α ((C+C*(2^(k+1)*M*C+1))*N) u
    refine HistJet.succ (A := fun x t => fderiv ℝ (fun y => u y t) x) hc
      (by positivity) (fun x hx => (hu.base hx).mono le_rfl ?_) (fun x hx => (hd x hx).1)
      (fun d => (hi d).mono le_rfl ?_)
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hn
    · change C*((2^(k+1)*M*(C*N)+N)*‖d‖) ≤ _
      rw [add_mul C,add_mul (C*N)]
      exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))

end FoldManifolds
