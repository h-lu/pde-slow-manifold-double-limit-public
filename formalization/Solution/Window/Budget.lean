module
public import Statement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite derivative budgets and the two model neighborhoods
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

theorem exists_Cutoff : ∃ χ, Cutoff χ := by
  refine ⟨fun x => Real.smoothTransition ((4-x)/3), ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => (4-x)/3))
  · intro x
    exact ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      fun h => Real.smoothTransition.one_of_one_le (by linarith),
      fun h => Real.smoothTransition.zero_of_nonpos (by linarith)⟩

theorem quadratic_smooth (a b : ℝ) : SmoothOnBox (quadratic a) b := by
  intro x _
  exact ⟨(by dsimp [quadratic]; fun_prop), contDiffAt_const⟩

theorem quadratic_admissible (a : ℝ) : Admissible (quadratic a) := by
  refine ⟨1, one_pos, quadratic_smooth a 1, |a|+1, by positivity, ?_⟩
  intro u v e _ he
  change |u^2 - v - a*v^2 - (u^2-v)| ≤ _
  rw [show u^2 - v - a*v^2 - (u^2-v) = -(a*v^2) by ring, abs_neg, abs_mul,
    abs_of_nonneg (sq_nonneg v)]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (by linarith [abs_nonneg (u*v), pow_nonneg (abs_nonneg u) 3])
    (sq_nonneg _) (by positivity)

theorem quadratic_flat : FlatPair (quadratic 2) := by
  refine ⟨rfl, 0, contDiff_const, ?_, fun x => by simp [quadratic]⟩
  intro j
  simp

theorem SmoothOnBox.budget {R : Reaction} {b : ℝ} (h : SmoothOnBox R b)
    (hb : 0 < b) (l : ℕ) : ∃ C, Budget l b C R := by
  have single : ∀ k : ℕ, ∃ M : ℝ, ∀ x ∈ closedBall (0 : ℝ × ℝ × ℝ) b,
      ‖iteratedFDeriv ℝ k R.f x‖ + ‖iteratedFDeriv ℝ k R.g x‖ ≤ M := by
    intro k
    have hc : ContinuousOn (fun x => ‖iteratedFDeriv ℝ k R.f x‖ + ‖iteratedFDeriv ℝ k R.g x‖)
        (closedBall (0 : ℝ × ℝ × ℝ) b) := by
      intro x hx
      have hs := h x hx
      exact (((hs.1.continuousAt_iteratedFDeriv (k := k) (by simp)).norm.add
        (hs.2.continuousAt_iteratedFDeriv (k := k) (by simp)).norm)).continuousWithinAt
    obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).bddAbove_image hc
    exact ⟨M, fun x hx => hM (mem_image_of_mem _ hx)⟩
  choose M hM using single
  obtain ⟨C,hC⟩ := ((finite_Iic l).image M).bddAbove
  refine ⟨max 1 C,hb,zero_lt_one.trans_le (le_max_left _ _),h,fun x hx k hk => ?_⟩
  exact (hM k x hx).trans ((hC (mem_image_of_mem M (mem_Iic.mpr hk))).trans (le_max_right _ _))

theorem Admissible.budget {R : Reaction} (h : Admissible R) (l : ℕ) :
    ∃ b C, Budget l b C R := by
  obtain ⟨b,hb,hR,_⟩ := h
  exact ⟨b,hR.budget hb l⟩

theorem near_self {R : Reaction} {b δ : ℝ} (h : SmoothOnBox R b) (hδ : 0 < δ)
    (l : ℕ) : Near l b δ R R := by
  refine ⟨h,fun _ _ _ _ => ?_⟩
  simpa using hδ

theorem Near.budget {R F₀ : Reaction} {l : ℕ} {b C δ : ℝ} (hn : Near l b δ R F₀)
    (h : Budget l b C F₀) (hδ : 0 < δ) : Budget l b (C+δ) R := by
  refine ⟨h.1,add_pos h.2.1 hδ,hn.1,fun x hx k hk => ?_⟩
  have hd := hn.2 x hx k hk
  obtain ⟨hf,hg⟩ := hn.1 x hx
  obtain ⟨hf',hg'⟩ := h.2.2.1 x hx
  rw [iteratedFDeriv_sub_apply (hf.of_le (by simp)) (hf'.of_le (by simp)),
    iteratedFDeriv_sub_apply (hg.of_le (by simp)) (hg'.of_le (by simp))] at hd
  have h₁ := norm_le_norm_sub_add (iteratedFDeriv ℝ k R.f x) (iteratedFDeriv ℝ k F₀.f x)
  have h₂ := norm_le_norm_sub_add (iteratedFDeriv ℝ k R.g x) (iteratedFDeriv ℝ k F₀.g x)
  linarith [h.2.2.2 x hx k hk]

theorem Budget.mono {R : Reaction} {l : ℕ} {b C D₀ : ℝ} (h : Budget l b C R)
    (hC : C ≤ D₀) : Budget l b D₀ R :=
  ⟨h.1, h.2.1.trans_le hC, h.2.2.1, fun x hx k hk => (h.2.2.2 x hx k hk).trans hC⟩

theorem Rich.models {l : ℕ} {K : Set Reaction} (h : Rich l K) :
    quadratic 0 ∈ K ∧ quadratic 2 ∈ K := by
  obtain ⟨_,m,_,b,_,δ,hδ,hK⟩ := h
  exact ⟨hK _ (quadratic_admissible _) (.inl (near_self (quadratic_smooth _ _) hδ _)),
    hK _ (quadratic_admissible _) (.inr (near_self (quadratic_smooth _ _) hδ _))⟩

/-- A single finite-order budget works on a relative neighborhood of both centers. -/
theorem rich_budget (l : ℕ) :
    ∃ D₀ > 0, ∃ K : Set Reaction, Rich l K ∧ ∀ R ∈ K, Budget l 1 D₀ R := by
  obtain ⟨C,hC⟩ := (quadratic_smooth 0 1).budget one_pos l
  obtain ⟨D₀,hD⟩ := (quadratic_smooth 2 1).budget one_pos l
  let K := {R | Admissible R ∧ (Near l 1 1 R (quadratic 0) ∨ Near l 1 1 R (quadratic 2))}
  have hK : Rich l K := ⟨fun _ h => h.1, l,le_rfl,1,one_pos,1,one_pos,fun _ ha hn => ⟨ha,hn⟩⟩
  refine ⟨max C D₀+1, add_pos (hC.2.1.trans_le (le_max_left _ _)) one_pos, K,hK,?_⟩
  rintro R ⟨_,hn|hn⟩
  · exact hn.budget (hC.mono (le_max_left _ _)) one_pos
  · exact hn.budget (hD.mono (le_max_right _ _)) one_pos

end FoldManifolds
