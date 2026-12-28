module
public import Solution.Dynamics.CutForce
public import Solution.Limits.Healthy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank-independent Lipschitz bounds on each side of the projected heat system
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {l n : ℕ} {K b C e t s : ℝ}

def cutConstant (χ : ℝ → ℝ) := 2*(1+4*(profileConstant χ : ℝ))

theorem cutConstant_nonneg (χ : ℝ → ℝ) : 0 ≤ cutConstant χ := by unfold cutConstant; positivity

theorem fast_sub (x y : E) : (x-y).fst = x.fst-y.fst := rfl
theorem slow_sub (x y : E) : (x-y).snd = x.snd-y.snd := rfl

theorem cutPoint_lipschitz (hχ : Cutoff p.χ) (hd : 0 < p.d) (hs : s ≤ p.h)
    (e t : ℝ) (x y : E) :
    ‖obs p s (cutPoint p e t x - cutPoint p e t y)‖ ≤
      cutConstant p.χ * ‖obs p s (x-y)‖ := by
  have h := cut_lipschitz hχ (profileConstant_spec hχ) hd hs
  have h₁ : ‖lower p s (x.fst-y.fst)‖ ≤ ‖obs p s (x-y)‖ :=
    WithLp.norm_fst_le _ (obs p s (x-y))
  have h₂ : ‖lower p s (x.snd-y.snd)‖ ≤ ‖obs p s (x-y)‖ :=
    WithLp.norm_snd_le _ (obs p s (x-y))
  apply (pair_norm_le _).trans
  change ‖lower p s (cut p x.fst - cut p y.fst)‖ +
    ‖lower p s (flat (clock p e t) + cut p x.snd - (flat (clock p e t) + cut p y.snd))‖ ≤ _
  rw [add_sub_add_left_eq_sub]
  rw [cutConstant,two_mul,add_mul]
  change _ ≤ (1+4*(profileConstant p.χ:ℝ))*‖obs p s (x-y)‖ + _
  exact add_le_add ((h _ _).trans (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    ((h _ _).trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))

def cutLip (p : Data) (l : ℕ) (b C : ℝ) :=
  compositionLip p b C l * cutConstant p.χ

theorem cutLip_nonneg (p : Data) (l : ℕ) (b C : ℝ) : 0 ≤ cutLip p l b C :=
  mul_nonneg (compositionLip_nonneg _ _ _ _) (cutConstant_nonneg _)

theorem Q_sub (x y : X) : Q (x-y) = Q x - Q y := removeCL.map_sub _ _

theorem lower_Q (hs : s ≤ p.h) (x : X) : lower p s (Q x) = Q (lower p s x) := by
  rw [Q,lower_sub p hs,lower_P p hs]; rfl

theorem CutDomain.estimate (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (ht : t ∈ Icc (past p e) (last p e)) (hs : s ∈ Icc (-p.h) p.h) (n : ℕ) (x y : E) :
    let u := cutForce p n e t x - cutForce p n e t y
    let D := cutLip p l b C * ‖obs p s (x-y)‖
    ‖lower p s u.fst‖ ≤ D ∧ ‖lower p s u.snd‖ ≤ e*D := by
  have hm {F : Scalar} (hf : ScalarBudget (l+1) b C F) :
      ‖lower p s (P n (composeX p F e (cutPoint p e t x)) -
          P n (composeX p F e (cutPoint p e t y)))‖ ≤
        cutLip p l b C * ‖obs p s (x-y)‖ := by
    rw [← P_sub,lower_P p hs.2,cutLip,mul_assoc]
    exact (norm_P_le _ _).trans ((composeX_lower h.order h.length h.alg hf h.jets hs
      (h.mem he ht _) (h.mem he ht _)).trans (mul_le_mul_of_nonneg_left
        (cutPoint_lipschitz h.cutoff h.scale hs.2 e t x y) (compositionLip_nonneg _ _ _ _)))
  refine ⟨hm h.budget.scalar.1,?_⟩
  simp only [slow_sub,cutForce_snd,← smul_sub,← Q_sub,lower_smul hs.2,
    norm_smul,Real.norm_eq_abs,abs_of_pos he.1,lower_Q hs.2]
  exact mul_le_mul_of_nonneg_left ((norm_Q_le _).trans (hm h.budget.scalar.2)) he.1.le

def forceLip (p : Data) (l : ℕ) (b C : ℝ) := (1+p.b)*cutLip p l b C

theorem CutDomain.lip_nonneg (h : CutDomain p l K b C) : 0 ≤ forceLip p l b C :=
  mul_nonneg (add_nonneg zero_le_one h.entry.le) (cutLip_nonneg _ _ _ _)

theorem CutDomain.lipschitz (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (ht : t ∈ Icc (past p e) (last p e)) (hs : s ∈ Icc (-p.h) p.h) (n : ℕ) (x y : E) :
    ‖obs p s (cutForce p n e t x - cutForce p n e t y)‖ ≤
      forceLip p l b C * ‖obs p s (x-y)‖ := by
  obtain ⟨h₁,h₂⟩ := h.estimate he ht hs n x y
  rw [forceLip,mul_assoc,add_mul,one_mul]
  exact (pair_norm_le _).trans (add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_right he.2
    (mul_nonneg (cutLip_nonneg _ _ _ _) (norm_nonneg _)))) )

theorem CutDomain.strong (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (ht : t ∈ Icc (past p e) (last p e)) (n : ℕ) (x y : E) :
    ‖cutForce p n e t x - cutForce p n e t y‖ ≤ forceLip p l b C * ‖x-y‖ := by
  simpa only [obs_self] using h.lipschitz he ht (s := p.h) ⟨by linarith [h.order],le_rfl⟩ n x y


end FoldManifolds
