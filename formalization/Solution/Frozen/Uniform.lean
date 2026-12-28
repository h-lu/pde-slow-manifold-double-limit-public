module
public import Solution.Frozen.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Lyapunov–Perron data for all ranks on one pair of fluctuation balls
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K A V Y Z L M A' V' a v : ℝ} {b θ : ℝ → ℝ} {R : Reaction}
  {x : D} {w : Phase} {y : Phase × D} {n k : ℕ}

variable {A₁ A₂ V₁ V₂ r : ℝ} {F : Phase × D → Phase}

theorem history_range (hL : 0 < p.L) : WeightRange p (μ p 1/5) (μ p 1/5) 2 := by
  have h := μ_pos p hL (by decide : 0 < 1)
  exact ⟨⟨by positivity,le_rfl,by linarith⟩,by norm_num; linarith⟩

theorem small_history (hL : 0 < p.L) (hy : 0 ≤ Y)
    (hr : r ∈ Ico 0 (μ p 1/5)) (hs : L + M*max Y Z ≤ r) (ht : r*Y+M*Z ≤ μ p 1*Y)
    (h : JetBounds (fullSlab Y V Z) 4 M F)
    (hf : ∀ a v c, (F ((a,0),par c (flat v))).2 = 0)
    (hl : ∀ a v c, |v| < V → ‖phasePartial F ((a,0),par c (flat v))‖ ≤ L) :
    SmoothPast p Y r (μ p 1/5) M (slowPatch V Z) F := by
  have hd (y : Phase × D) (hy : y ∈ fullSlab Y V Z) : ‖phasePartial F y‖ ≤ r :=
    phasePartial_bound h hy (hl _ _ _ hy.2.1) hs
  refine ⟨slowPatch_open _ _,slowPatch_convex _ _,history_range hL,hr,
    fun x hx => ⟨hy,hr,(history_range hL).toWeightGap,?_,⟨M,h.nn,?_⟩,?_,?_⟩,h,hd⟩
  · exact h.cont.comp (continuous_id'.prodMk (continuous_const (y := x))).continuousOn
      (fun _ hw => ⟨hw,hx⟩)
  · exact fun w hw => h.norm_le (show (w,x) ∈ fullSlab Y V Z from ⟨hw,hx⟩)
  · exact fun _ hw => (phase_high h hd hr.1 hf hx hw).trans ht
  · exact fun _ hw _ hu => phase_difference h hd hx hw hu

theorem SectionBox.uniform_history (h : SectionBox p A V L b)
    (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
    (he : ZeroExtension p A₂ V₂ R) (hs : Saturation A₁ A' θ)
    (hau : A' < A₂) (hav : A₂ ≤ A) (hbv : V₂ ≤ V) (hv : 0 < V₂) :
    ∃ M ≥ 0, ∃ r ∈ Ioo L (μ p 1/5),
      ∀ᶠ Y in 𝓝[>] (0:ℝ), ∀ᶠ Z in 𝓝[>] (0:ℝ), ∀ n,
        SmoothPast p Y r (μ p 1/5) M (slowPatch V₂ Z) (frozenForce p R θ n) := by
  obtain ⟨M,hm,hM⟩ := frozenForce_jets hh hL ha he.fast hs hv.le
  obtain ⟨r,hr,hr'⟩ := exists_between (show L < μ p 1/5 by linarith [h.gap])
  have hp := μ_pos p hL (by decide : 0 < 1)
  have h₁ : ∀ᶠ Y in 𝓝 (0:ℝ), L+M*Y < r := by
    exact (continuous_const.add (continuous_const.mul continuous_id') :
      Continuous (fun Y => L+M*Y)).continuousAt.eventually (gt_mem_nhds (by simpa using hr))
  refine ⟨M,hm,r,⟨hr,hr'⟩,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h₁,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with Y hY hsY hy
  have hY' : 0 < Y := hY
  have h₂ : ∀ᶠ Z in 𝓝 (0:ℝ), r*Y+M*Z < μ p 1*Y := by
    refine (continuous_const.add (continuous_const.mul continuous_id') :
      Continuous (fun Z => r*Y+M*Z)).continuousAt.eventually (gt_mem_nhds ?_)
    simpa using (mul_lt_mul_of_pos_right (show r < μ p 1 by linarith) hY')
  filter_upwards [mem_nhdsWithin_of_mem_nhds h₂,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hY')] with Z ht hz
  intro n
  have hz' : Z ≤ Y := (show Z < Y from hz).le
  have hy' : Y ≤ 1 := (show Y < 1 from hy).le
  exact small_history hL hY'.le ⟨(h.rate.trans hr).le,hr'⟩
    (by rw [max_eq_left hz']; exact hsY.le) ht.le
    ((hM n).restrict (fullSlab_mono hy' (hz'.trans hy')))
    (fun a v c => by rw [frozenForce_flat hh hL])
    (fun a v c => h.phase_rate hh hL ha he hs hau hav hbv n a c)

end FoldManifolds

