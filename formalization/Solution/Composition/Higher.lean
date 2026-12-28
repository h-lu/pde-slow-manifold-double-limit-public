module
public import Solution.Composition.Chain
public import Solution.Scalar.Partials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform finite-jet composition estimate at any positive order
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {S : Finset ℕ} {F : Scalar} {b C e s a M : ℝ} {l : ℕ}
  {u v : ℕ → ℝ}

def compCost (p : Data) (C M : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, s =>
    if s ≤ 1 then 2*C^2*(1+M) else
    let a := max 1 (s-1)
    let D := compCost p C M n a
    D + 2 * (productScale {p with h := a})^2 * D * M

theorem chain_pair_cost (hL : 0 < p.L) (ha : 1/2 < a) (hs : s-1 ∈ Icc (-a) a)
    (h : ScalarBudget (l+1) b C F) (hp : ValidPolys p S u v e b) (r : Finset ℕ)
    {D : ℝ} (hd : ∀ d : BoxPoint, ‖d‖ = 1 →
      energySum p a (interactions S r) (scalarMode p (evalPoly p S (partialScalar F d) e u v)) ≤ D)
    (hm : sumEnergy p s S u v ≤ M) :
    energySum p (s-1) r (analysisRow p (sine p) (evalPolyD p S F e u v)) ≤
      2*(productScale {p with h := a})^2*D*M := by
  have hc (d : BoxPoint) (hn : ‖d‖ = 1) (c : ℕ → ℝ) :
      ContinuousOn (chainTerm p S F e u v d c) (spatial p) :=
    (evalPoly_continuous (h.partial hn) hp).fun_mul (polyD_continuous p S c).continuousOn
  have hbd (d : BoxPoint) (hn : ‖d‖ = 1) (c : ℕ → ℝ) :
      energySum p (s-1) r (analysisRow p (sine p) (chainTerm p S F e u v d c)) ≤
        (productScale {p with h := a})^2 * D * energySum p s S c :=
    (chain_cost hL ha hs h hp hn r c).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd d hn) (sq_nonneg _))
        (energySum_nonneg _ _ _ _))
  rw [funext (chain_split p S F e u v),show analysisRow p (sine p) _ = _ from
    funext (fun j => analysisRow_add hL (hc eU norm_eU u) (hc eV norm_eV v) j
      (continuous_sine p j))]
  refine (energySum_add_le _ _ _ _ _).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (hbd eU norm_eU u) (hbd eV norm_eV v)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  have hD := (energySum_nonneg _ _ _ _).trans (hd eU norm_eU)
  rw [← mul_add,← sumEnergy_eq,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem evalPoly_cost (hL : 0 < p.L) (h : ScalarBudget l b C F)
    (hp : ValidPolys p S u v e b) (hs : s ∈ Ioc (0:ℝ) l)
    (hm : sumEnergy p s S u v ≤ M) (r : Finset ℕ) :
    energySum p s r (scalarMode p (evalPoly p S F e u v)) ≤ compCost p C M l s := by
  induction l generalizing s F r with
  | zero => simp at hs
  | succ l ih =>
    simp only [compCost]
    split
    next h1 =>
      exact (evalPoly_fractional hL h (by omega) hp ⟨hs.1,h1⟩ r).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right hm _) (by positivity))
    next h1 =>
      have hs' := hs.2
      rw [Nat.cast_add,Nat.cast_one] at hs'
      have hn : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (by intro he; rw [he,Nat.cast_zero] at hs'; linarith)
      let a := max 1 (s-1)
      have hsa : s-1 ≤ a := le_max_right _ _
      have ha : 1 ≤ a := le_max_left _ _
      have hai : a ∈ Ioc (0:ℝ) l := ⟨by linarith,max_le (by exact_mod_cast hn) (by linarith)⟩
      have hma := (sumEnergy_mono p (show a ≤ s from max_le (by linarith) (by linarith)) S u v).trans hm
      rw [energySum_step hL (evalPoly_continuous h hp) (evalPolyD_continuous h hp)
        (fun _ ht => evalPoly_deriv h hp ht)]
      exact add_le_add ((energySum_mono p hsa _ _).trans (ih h.restrict hai hma _))
        (chain_pair_cost (a := a) hL (by linarith) ⟨by linarith,hsa⟩ h hp r
          (fun _ hd => ih (h.partial hd) hai hma _) hm)


end FoldManifolds
