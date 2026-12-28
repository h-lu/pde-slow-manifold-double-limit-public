module
public import Solution.Transport.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous construction and propagation for all ranks, radii and anchors
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {l : ℕ} {K b C C₀ M : ℝ}

theorem first_rate_limit (hL : 0 < p.L) (hB : 0 < p.B) :
    Tendsto (fun e => μ p (J p e)/2) (𝓝[>] 0) atTop := by
  have h₁ : Tendsto (fun t => (J p t:ℝ)) (𝓝[>] 0) atTop :=
    tendsto_natCast_atTop_atTop.comp (J_tendsto p hB)
  simp only [μ_eq_mul_sq p (J p _)]
  exact (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp h₁).atTop_mul_const
    (μ_pos p hL (by decide : 0 < 1))).atTop_div_const (by norm_num)

def chartFrame (p : Data) (n : ℕ) (e : ℝ) (A : ℝ → ℝ) (k : Critical) :=
  withLabels p e (assemble p n e (initFrame p n e A k))

theorem UniformSteps.construct (hs : UniformSteps p C₀ M) (h : CutDomain p l K b C)
    (hB : 0 < p.B) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ r, ∀ n, ∀ d k, let a := {p with r := r}
      FrozenGraph a n d k → ∀ A, let m := chartFrame a n e A k
        Construction a n e A k m ∧
        (∀ x ∈ cylinder n (horizon a e) (2*r), Propagates a n e m x) ∧
        ∀ x ∈ cylinder n (horizon a e) (2*r), ∀ N, J a e ≤ N → ∀ i ∈ Icc (-a.h) a.h,
          ‖obs a i (remainder a n e m N x)‖ ≤ Real.exp (C₀/e)*sumLoss a *
            (N:ℝ)^(i-a.h-deltaH a) * ‖high a e x.snd‖ := by
  filter_upwards [hs,Ioc_mem_nhdsGT h.entry,(first_rate_limit h.length hB).eventually
    (eventually_ge_atTop (cutLip p l b C*M))] with e hs' he hm r n d k
  intro a hg A
  have ho := (hs'.2 r n).2.1
  have hc := (h.resize r).construction he ho hg A
  have hl : cutLip a l b C = cutLip p l b C := by
    unfold cutLip compositionLip compositionBound
    rw [compCost_congr (u := p) (show a.L = p.L from rfl)]
    rfl
  have hm' : cutLip a l b C*M ≤ μ a (J a e)/2 := by rw [hl]; exact hm
  exact ⟨hc.withLabels,fun _ hx => (h.resize r).propagates he ho hm' hc hx,
    fun _ hx _ hN _ hi => hc.withLabels.tail_value ho h.order h.length h.entry he.1
      (Real.exp_pos _).le hx hN hi⟩


end FoldManifolds
