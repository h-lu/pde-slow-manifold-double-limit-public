module
public import Solution.Orders.Omitted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dissipation and a slow forcing estimate on the entrance strip
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}

theorem ForceJets.secant_bound (h : ForceJets p l K b C M)
    (hf : ScalarBudget (l+1) b C F) (hx : w ∈ fieldRegion K b e)
    (hy : w' ∈ fieldRegion K b e) (hs : s ∈ Icc (-p.h) p.h) (n : ℕ) :
    ‖secant p n s e F w w'‖ ≤ compositionLip p b C l * ‖obs p s (w-w')‖ :=
  (seen_bound _ _ _ _).trans (composeX_lower h.order h.length h.alg hf h.jets hs hx hy)

theorem ForceJets.secant_fast (h : ForceJets p l K b C M)
    (he : |e| ≤ p.b) (ha : |a| ≤ p.d) (hv : |v| ≤ 2*p.b) (he' : |e| ≤ r)
    (hx : w ∈ fieldRegion K b e) (hy : w' ∈ fieldRegion K b e)
    (hr : ‖w-flatPair a v‖ ≤ r) (hr' : ‖w'-flatPair a v‖ ≤ r)
    (hs : s ∈ Icc (-p.h) p.h) (n : ℕ) :
    ‖secant p n s e p.R.f w w' -
      (fu p.R (a,v,0) • seen p n s (w.fst-w'.fst) +
       fv p.R (a,v,0) • seen p n s (w.snd-w'.snd))‖ ≤
      slopeCost p l b C*r*(‖lower p s (w.fst-w'.fst)‖+‖lower p s (w.snd-w'.snd)‖) := by
  have hg := (seen_bound _ n _ _).trans (h.linear_secant h.extra.scalar.1 he ha hv he' hx hy hr hr' hs)
  rw [seen_sub hs.2,seen_add hs.2,seen_smul hs.2,seen_smul hs.2] at hg
  exact hg

def stripRate (p : Data) (l : ℕ) (b C : ℝ) :=
  compositionLip p b C l + (velDamp p+|qb p|)

theorem Sections.strip_lip (h : Sections p) :
    compositionLip p b C l ≤ stripRate p l b C :=
  le_add_of_nonneg_right (add_nonneg h.damping.le (abs_nonneg _))

theorem OrderPair.slow_load (o : OrderPair p n m l K b C e u v r a s Δ Y Z)
    (h : ForceJets p l K b C M) (ht : t ∈ Icc 0 u) (ht' : t ∈ Icc 0 v) :
    ‖dSlowLoad p n s e Y Z t‖ ≤ e*compositionLip p b C l*
      (‖fastDiff p n s Y Z t‖+‖slowDiff p n s Y Z t‖+2*rowLoss p l b C*Δ) := by
  rw [dSlowLoad,norm_smul,Real.norm_of_nonneg o.low.rate.le,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_Q_le _).trans
    ((h.secant_bound h.budget.scalar.2 (o.low.region _ ht) (o.high.region _ ht') o.order n).trans
      (mul_le_mul_of_nonneg_left (o.measured h ht ht') (compositionLip_nonneg _ _ _ _)))) o.low.rate.le

theorem OrderPair.damped (o : OrderPair p n m l K b C e u v r a s Δ Y Z)
    (h : ForceJets p l K b C M) (h₀ : Sections p) (he : e ≤ p.b) (he' : e ≤ D₀)
    (hc : slopeCost p l b C*D₀ ≤ velDamp p)
    (ht : t ∈ Icc 0 u) (ht' : t ∈ Icc 0 v)
    (hx : ‖Y t-flatPair (ub p) p.b‖ ≤ D₀) (hy : ‖Z t-flatPair (ub p) p.b‖ ≤ D₀) :
    ‖dFastLoad p n s e Y Z t + (-pb p) • fastDiff p n s Y Z t‖ ≤
      (-pb p)/2*‖fastDiff p n s Y Z t‖+stripRate p l b C*(‖slowDiff p n s Y Z t‖+2*rowLoss p l b C*Δ) := by
  have hi := h.secant_fast ((abs_of_pos o.low.rate).trans_le he) ((le_max_left _ _).trans
    h₀.2.2.1.le) ((abs_of_pos h₀.1).trans_le (by linarith [h₀.1]))
    ((abs_of_pos o.low.rate).trans_le he') (o.low.region _ ht) (o.high.region _ ht') hx hy o.order n
  rw [h₀.entry_derivatives.1,h₀.entry_derivatives.2,← sub_sub] at hi
  rw [neg_smul,← sub_eq_add_neg]
  refine (norm_le_norm_sub_add _ (qb p • slowDiff p n s Y Z t)).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have hh := hi.trans (mul_le_mul hc (add_le_add (o.measure_fast h ht ht') (o.measure_slow h ht ht'))
    (by positivity) h₀.damping.le)
  rw [← o.clock_eq ht ht'] at hh
  have hk := mul_nonneg (zero_le_one.trans (rowLoss_one (l := l) (b := b) (C := C) h.length)) o.nn
  refine (add_le_add hh le_rfl).trans ?_
  unfold fastDiff stripRate velDamp
  linarith only [mul_nonneg (compositionLip_nonneg p b C l)
    (add_nonneg (norm_nonneg (slowDiff p n s Y Z t)) (mul_nonneg zero_le_two hk)),
    mul_nonneg (abs_nonneg (qb p)) hk]

end FoldManifolds
