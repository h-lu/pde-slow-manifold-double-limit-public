module
public import Solution.Damped.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A relative span estimate with no change of the common exponent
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
variable {O U Λ Q₀ d₀ C₀ : ℝ}

theorem Separated.damped (hs : Separated p C₀ e) (hC : 0 < C₀) (he : 0 < e)
    (h₀ : 2*rowSumCost p*e < C₀) :
    Real.exp (C₀/e) * (2*rowSumCost p*bandSize C₀ e^36 * logLoss p (J p e)) ≤ e^10 := by
  let E₁ := Real.exp (C₀/e)
  have hp : 1 ≤ E₁ := Real.one_le_exp_iff.mpr (div_pos hC he).le
  have hn := zero_le_one.trans hp
  have hr : 2*rowSumCost p ≤ E₁ :=
    (le_div_iff₀ he |>.mpr h₀.le).trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _))
  rw [show (36:ℕ) = 6*6 by decide,pow_mul,bandSize_pow,← mul_assoc]
  have ht : E₁*(2*rowSumCost p*E₁^6) ≤ E₁^10 := by
    refine le_trans ?_ (pow_le_pow_right₀ hp (by decide : 8 ≤ 10))
    linarith only [mul_le_mul_of_nonneg_right hr (pow_nonneg hn 7)]
  refine (mul_le_mul_of_nonneg_right ht (logLoss_pos p (J_pos p e)).le).trans ?_
  rw [logLoss,← mul_assoc]
  exact hs

def SampleComparison (p : Data) (e : ℝ) (n : ℕ) (f : Frame) :=
  ∀ x ∈ strip (horizon p e) (2*p.r), 1 ≤ x.fst → Cooled p n e x →
    RelativeSpan (baseColumn p n e f x) (fderiv ℝ (lift n f.ψ) x) (4*e^9)

theorem PricedCharts.relative (q : PricedCharts p l K b C M H a T C₀ δ S) (hB : 1 ≤ p.B) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n, SampleComparison p e n (S.m e n) := by
  filter_upwards [Ioc_mem_nhdsGT q.small.1,
    starting_cut q.force.length hB q.force.lip_nonneg,
    wide_barrier q.force.length hB (barrierRate p (forceLip p l b C)),
    full_damping q.force.length hB (barrierExponent p (forceLip p l b C)),
    tiny_mul (2*rowSumCost p) q.exponent] with e he hcut hm hd ht n x hx hx' hc
  obtain ⟨D₀,hb⟩ := hcut
  have hs := (q.start e he).1
  have he₁ : e ∈ Ioc 0 (1/16) := ⟨he.1,he.2.trans q.small.2.le⟩
  exact (q.recovery he n).relative_span hb hx hx' hm
    (hc.compensate q.force.toCutDomain ⟨he.1,he₁.2.trans (by norm_num)⟩ hx' hd)
    (Real.one_le_exp_iff.mpr (div_pos q.exponent he.1).le)
    (hs.damped q.exponent he.1 ht) (hs.small q.exponent.le he₁).1

end FoldManifolds

