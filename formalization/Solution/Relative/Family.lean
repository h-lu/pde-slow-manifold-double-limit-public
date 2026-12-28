module
public import Solution.Relative.Lift
public import Solution.Plane.Normal
public import Solution.Recovery.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform relative estimate for the selected charts
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}

variable {c C₀ η ε : ℝ} {P Q : Col}

theorem RelativeSpan.covers (hr : RelativeSpan P Q η) (hp : CoversRow P m ε)
    (hε : ε ≤ 1) (hη : 0 ≤ η) : CoversRow Q m (ε+3*η) := by
  intro α β hα hβ
  obtain ⟨u,hu⟩ := hp _ _ hα hβ
  obtain ⟨v,hv⟩ := hr u
  have h : ‖P u‖ ≤ 3 := by
    linarith only [hu,hε,hα,hβ,singlePair_bound m α β,
      norm_le_norm_sub_add (P u) (singlePair m α β)]
  refine ⟨v,(norm_sub_le_norm_sub_add_norm_sub _ (P u) _).trans ?_⟩
  linarith only [hu,hv,mul_le_mul_of_nonneg_left h hη]

theorem Separated.triple_cost (hs : Separated p (max C₀ (max c R)) e)
    (hC : 0 ≤ C₀) (he : 0 < e) :
    Real.exp (c/e)*(Real.exp (C₀/e)*logLoss p (J p e))*Real.exp (R/e) ≤ e^10 := by
  let A := max C₀ (max c R)
  have hu : 1 ≤ Real.exp (A/e) := Real.one_le_exp_iff.mpr
    (div_nonneg (hC.trans (le_max_left _ _)) he.le)
  have ha {a : ℝ} (hh : a ≤ A) : Real.exp (a/e) ≤ Real.exp (A/e) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hh he.le)
  have hb : Real.exp (c/e)*Real.exp (C₀/e)*Real.exp (R/e) ≤ Real.exp (A/e)^10 := by
    refine le_trans ?_ (pow_le_pow_right₀ hu (by decide : 3 ≤ 10))
    rw [pow_succ,sq]
    exact mul_le_mul (mul_le_mul (ha ((le_max_left _ _).trans (le_max_right _ _)))
      (ha (le_max_left _ _)) (Real.exp_pos _).le (Real.exp_pos _).le)
      (ha ((le_max_right _ _).trans (le_max_right _ _))) (Real.exp_pos _).le (by positivity)
  rw [← mul_assoc,mul_right_comm _ (logLoss _ _)]
  refine (mul_le_mul_of_nonneg_right hb (logLoss_pos _ (J_pos _ _)).le).trans ?_
  rw [logLoss,← mul_assoc]
  exact hs

def relativeThreshold (p : Data) (l : ℕ) (b C c : ℝ) :=
  (10*max c (barrierExponent p (forceLip p l b C))+1)/deltaH p

def FullComparison (p : Data) (e : ℝ) (n : ℕ) (f : Frame) :=
  ∀ x ∈ jetDomain p e, 1 ≤ x.fst →
    RelativeSpan (baseColumn p n e f x) (fderiv ℝ (lift n f.ψ) x) (4*e^9)

theorem EmbeddedCharts.relative (q : EmbeddedCharts p l K b C M a T c δ S)
    (hc : 0 ≤ c) (hB : 1 ≤ p.B) (hb : relativeThreshold p l b C c ≤ p.B) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n, FullComparison p e n (S.m e n) := by
  filter_upwards [Ioc_mem_nhdsGT q.small.1,
    starting_cut q.force.length hB q.force.lip_nonneg,
    eventually_separated p q.force.order hB hb] with e he hcut hs n x hx ht
  obtain ⟨D₀,hb'⟩ := hcut
  have hp := (q.strips _ he).1
  have h₁ := (q.start _ he).1
  have h₂ : Separated p (max S.C₀ (max c (barrierExponent p (forceLip p l b C)))) e := by
    rcases le_total S.C₀ (max c (barrierExponent p (forceLip p l b C))) with hh|hh
    · rw [max_eq_right hh]; exact hs
    rw [max_eq_left hh]; exact h₁
  have hh := logLoss_pos p (J_pos p e)
  have h₀ := (lateTime_budget q.force.toCutDomain he.1 hp.first (le_refl (1:ℝ))).one
  have hh' := (le_mul_of_one_le_right (q.plan he n).price_nn h₀).trans hp.jets
  exact (q.recovery he n).relative_span hb' hx ht hp.first
    (Real.one_le_exp_iff.mpr (div_nonneg hc he.1.le))
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hh' hh.le) (Real.exp_pos _).le) (Real.exp_pos _).le).trans
        (h₂.triple_cost q.exponent.le he.1))
    ((mul_le_mul_of_nonneg_right hp.jets hh.le).trans
      (h₁.small q.exponent.le ⟨he.1,he.2.trans q.small.2.le⟩).1)

end FoldManifolds

