module
public import Solution.Pairs.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Support of the second variation at finite and infinite ranks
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

def pickRow (m : ℕ) (x : E) := singlePair m (x.fst m) (x.snd m)

theorem pickRow_bound (m : ℕ) (x : E) : ‖pickRow m x‖ ≤ 2*‖x‖ := by
  refine (singlePair_bound _ _ _).trans ?_
  rw [two_mul]
  exact add_le_add ((coord_le _ _).trans (WithLp.norm_fst_le _ _))
    ((coord_le _ _).trans (WithLp.norm_snd_le _ _))

theorem twoRows (hi : i ≠ j) (hx : ∀ m, m ≠ i → m ≠ j → x.fst m = 0 ∧ x.snd m = 0) :
    x = pickRow i x + pickRow j x := by
  have h : x - pickRow j x = pickRow i x := by
    have he : (x-pickRow j x).fst i = x.fst i ∧ (x-pickRow j x).snd i = x.snd i := by
      simp only [fast_sub,slow_sub,lp.coeFn_sub,Pi.sub_apply,pickRow,
        (singlePair_zero hi _ _).1,(singlePair_zero hi _ _).2,sub_zero,and_self]
    refine (singlePair_eq (j := i) ?_).trans (by rw [he.1,he.2]; rfl)
    intro m hm
    simp only [fast_sub,slow_sub,lp.coeFn_sub,Pi.sub_apply,pickRow]
    obtain rfl|hj := eq_or_ne m j
    · simp
    rw [(singlePair_zero hj _ _).1,(singlePair_zero hj _ _).2,sub_zero,sub_zero]
    exact hx _ hm hj
  exact sub_eq_iff_eq_add.mp h

namespace WavePair
variable (g : WavePair p n l K b C M e τ T δ N D₀ H A k i j Y)
include g

theorem missing (hm : ¬keeps n m) (ht : t ∈ Icc τ T) :
    (Y t).fst m = 0 ∧ (Y t).snd m = 0 := by
  have hz := g.seed_fast m
  rw [ite_eq_right hm,mul_zero] at hz
  obtain ⟨hf,hs⟩ := g.mixed.evolution.2.2.2.2 m
  refine ⟨hf.zero_load ht hz ?_,hs.zero_load ht (g.seed_slow _) ?_⟩
  · intro s hu
    have hi := Icc_subset_Icc_right ht.2 hu
    dsimp only
    rw [WithLp.add_fst,lp.coeFn_add,Pi.add_apply,(g.loads hi m).1,ite_eq_right hm,add_zero,
      g.rhs_apply g.small (g.range (g.span hi)),pt_fst,P_apply,ite_eq_right hm]
  intro s hu
  have hi := Icc_subset_Icc_right ht.2 hu
  dsimp only
  rw [WithLp.add_snd,lp.coeFn_add,Pi.add_apply,(g.loads hi m).2,ite_eq_right hm,mul_zero,add_zero,
    g.rhs_apply g.small (g.range (g.span hi)),pt_snd,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    Q_apply,P_apply,ite_eq_right hm,ite_self,mul_zero]

theorem nonresonant (hs : i+j ≠ m) (hb : beat i j ≠ m) (ht : t ∈ Icc τ T) :
    (Y t).fst m = 0 ∧ (Y t).snd m = 0 := by
  by_cases hk : keeps n m
  · have hw := pairWeight_zero g.length hs hb
    have fg := g.forced hk
    have hh : WaveEq ((waveMatrix p A e).row m) e (μ p m) τ T
        (fun t => (Y t).fst m) (fun t => (Y t).snd m) :=
      ⟨fg.fst,fg.snd,fun t ht => by
        simpa only [hw,zero_mul,mul_zero,add_zero] using fg.ode t ht⟩
    have hz := g.seed_fast m
    rw [ite_eq_left hk,hw,zero_mul,mul_zero] at hz
    exact hh.zero (g.cap.row _) ⟨g.small.1.le,g.one⟩ (μ_nonneg _ _) hz (g.seed_slow _) ht
  exact g.missing hk ht

theorem decomposition (ht : t ∈ Icc τ T) :
    Y t = pickRow (beat i j) (Y t) + pickRow (i+j) (Y t) := by
  have := g.first
  have := g.second
  exact twoRows (by unfold beat; omega) (fun _ hi hj => g.nonresonant hj.symm hi.symm ht)

theorem difference_kept : keeps n (beat i j) := by
  have := g.left
  have := g.right
  unfold keeps beat at *
  omega

end WavePair

end FoldManifolds

