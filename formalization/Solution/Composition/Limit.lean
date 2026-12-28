module
public import Solution.Composition.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passage from arbitrary partial polynomials to the full Neumann series
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K C b e M : ℝ} {F : Scalar} {l : ℕ} {x : E}

theorem scalarMode_limit (hL : 0 < p.L) {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hc : ∀ n, ContinuousOn (g n) (spatial p))
    (hb : ∀ n, ∀ s ∈ spatial p, |g n s| ≤ C)
    (ht : ∀ s ∈ spatial p, Tendsto (fun n => g n s) atTop (𝓝 (f s))) (j : ℕ) :
    Tendsto (fun n => scalarMode p (g n) j) atTop (𝓝 (scalarMode p f j)) := by
  refine Tendsto.div_const ?_ _
  have hI : uIoc (-p.L/2) (p.L/2) ⊆ spatial p := by
    rw [uIoc_of_le (spatial_le p hL)]; exact Ioc_subset_Icc_self
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C*2)
  · exact Eventually.of_forall fun n =>
      (((hc n).fun_mul (continuous_basis p j).continuousOn).mono hI).aestronglyMeasurable
        measurableSet_uIoc
  · exact Eventually.of_forall fun n => Eventually.of_forall fun s hs => by
      dsimp
      rw [abs_mul]
      exact mul_le_mul (hb n s (hI hs)) (abs_basis_le p _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (hb n s (hI hs)))
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun s hs => (ht s (hI hs)).mul_const _

theorem energySum_limit (p : Data) {c : ℕ → ℕ → ℝ} {f : ℕ → ℝ}
    (ht : ∀ j, Tendsto (fun n => c n j) atTop (𝓝 (f j))) (s : ℝ)
    (r : Finset ℕ) : Tendsto (fun n => energySum p s r (c n)) atTop (𝓝 (energySum p s r f)) :=
  tendsto_finsetSum r fun j _ => ((ht j).pow _).const_mul _

theorem pack_energy (p : Data) {c : ℕ → ℝ} {s D : ℝ}
    (h : ∀ S, energySum p s S c ≤ D) :
    let w := fun j => (q p j)^(s/2)*c j
    Memℓp w 2 ∧ ‖pack w‖^2 ≤ D := by
  intro w
  have h' (S : Finset ℕ) : ∑ j ∈ S, (w j)^2 ≤ D := by
    refine le_trans (le_of_eq ?_) (h S)
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [w]
    rw [mul_pow,← Real.rpow_mul_natCast (q_pos p j).le]
    norm_num
  have hm := mem_sq_iff.mpr (summable_of_sum_le (fun j => sq_nonneg _) h')
  refine ⟨hm,le_of_tendsto (hasSum_sq _) (Eventually.of_forall fun S => ?_)⟩
  simpa only [pack_apply hm] using h' S

variable (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
  (hx : FieldBox K b e x)
include hh hL ha hx

theorem FieldBox.mode_bound (hf : ScalarBudget l b C F) (hl : p.h ≤ l)
    (hm : ‖x‖^2 ≤ M) :
    Memℓp (mode p F e x) 2 ∧ ‖pack (mode p F e x)‖^2 ≤ compCost p C M l p.h := by
  let f := fun n => evalPoly p (Finset.range n) F e (coeff p x.fst) (coeff p x.snd)
  have ht (j : ℕ) : Tendsto (fun n => scalarMode p (f n) j) atTop
      (𝓝 (scalarMode p (atField p F e x) j)) := by
    refine scalarMode_limit hL (fun n => evalPoly_continuous hf (hx.polys ha _))
      (fun n s hs => hf.value ((hx.polys ha _).mem hs)) ?_ j
    intro s _
    exact (hf.2 _ (hx.mem ha s)).1.continuousAt.tendsto.comp
      ((hasSum_field p hh hL x.fst s).tendsto_sum_nat.prodMk_nhds
        ((hasSum_field p hh hL x.snd s).tendsto_sum_nat.prodMk_nhds tendsto_const_nhds))
  refine pack_energy p (c := scalarMode p (atField p F e x)) (s := p.h) fun S => ?_
  refine le_of_tendsto (energySum_limit p ht _ _) (Eventually.of_forall fun n => ?_)
  exact evalPoly_cost hL hf (hx.polys ha _) ⟨by linarith,hl⟩
    ((sumEnergy_coeff p _ _).trans hm) _

theorem FieldBox.regular (hr : Budget l b C p.R) (hl : p.h ≤ l) :
    Regular p e x := by
  obtain ⟨hf,hg⟩ := hr.scalar
  refine ⟨(hx.mode_bound hh hL ha hf hl le_rfl).1,(hx.mode_bound hh hL ha hg hl le_rfl).1,
    ?_,fun s _ => ⟨(hf.2 _ (hx.mem ha s)).1,(hg.2 _ (hx.mem ha s)).1⟩⟩
  intro j F hF
  have hc : Continuous (atField p F e x) := by
    rcases hF with rfl | hF
    · exact hx.continuous ha hh hL hf
    · rw [mem_singleton_iff] at hF; rw [hF]; exact hx.continuous ha hh hL hg
  exact (hc.fun_mul (continuous_basis p j)).intervalIntegrable _ _


end FoldManifolds
