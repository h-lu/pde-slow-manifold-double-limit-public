module
public import Solution.Comparison.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The selected charts satisfy the common-label bounds with one exponent
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H D R c C₀ : ℝ}

variable {r : ℝ} {κ : ℕ → Critical}

theorem compositionBound_resize (p : Data) (r b C : ℝ) (l : ℕ) :
    compositionBound {p with r := r} b C l = compositionBound p b C l := by
  unfold compositionBound
  rw [compCost_congr (p := {p with r := r}) (u := p) rfl]

theorem stableColumn_resize (p : Data) (r b C M : ℝ) (l : ℕ) :
    stableColumn {p with r := r} l b C M = stableColumn p l b C M := by
  unfold stableColumn columnUniform strongStep strongConstant slowCharge jacLip forceLip
    cutLip compositionLip
  rw [compositionBound_resize]
  rfl

theorem mixedExponent_resize (p : Data) (r b C : ℝ) (l : ℕ) :
    mixedExponent {p with r := r} l b C = mixedExponent p l b C := by
  unfold mixedExponent stepExponent forceLip cutLip compositionLip
  rw [compositionBound_resize]
  rfl

theorem stable_radius (p : Data) (l : ℕ) (b C M : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 2*r ≤ 1 ∧ 4*stableColumn {p with r := r} l b C M*(2*r) ≤ 1/4 := by
  have ht : Tendsto (fun r : ℝ => 4*stableColumn p l b C M*(2*r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => 4*stableColumn p l b C M*(2*r)) by
      fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/2),
    ht.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/4))] with r hr hg
  rw [stableColumn_resize]
  exact ⟨by linarith [hr.2],hg⟩

structure ComparedCharts (p : Data) (c M c' : ℝ) (S : Family) : Prop extends
    StartingCharts p c M S where
  through : ∀ e ∈ Ioc 0 S.ε₀, ∀ n,
    StarterBounds p S n e (Real.exp (c'/e)) ∧ PrefixComparison p S n e (Real.exp (S.C₀/e))

theorem ChartPlan.comparison (q : ChartPlan p C₀)
    (h : ForceJets p l K b C M) (hs : Sections p) (hc : mixedExponent p l b C ≤ c)
    (hC : 400*c ≤ C₀) (hb : 1 ≤ p.B) (hB : (10*C₀+1)/deltaH p ≤ p.B) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ E ∈ Ioc 0 q.E, ∀ κ : ℕ → Critical,
      (∀ n, EntranceData {p with r := r} n (κ n)) →
      ∀ raw E', E' ∈ Ioc 0 E →
      ComparedCharts {p with r := r} q.c q.M c (q.family r E' κ raw) := by
  have hc' := h.exponent_pos.trans_le hc
  obtain ⟨δ,_,hd⟩ := hs.root_domain h.order h.length h.alg
  obtain ⟨E₁,hE,hy⟩ := q.starting h hs (hc.trans (by linarith))
  filter_upwards [stable_radius p l b C M,hd,hy] with r hr hδ h₀
  let a := {p with r := r}
  have hh : mixedExponent a l b C ≤ c := by rw [mixedExponent_resize]; exact hc
  obtain ⟨E,hE',hg⟩ := short_parameter (((h.resize r).compare_window hh hC hb hB hr.1 hr.2).and
    (((h.resize r).start_gate hh δ).and
      (Ioc_mem_nhdsGT hE.1 : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioc 0 E₁)))
  have h₁ := (hg _ ⟨hE'.1,le_rfl⟩).2.2.2
  refine ⟨E,⟨hE'.1,h₁.trans hE.2⟩,fun κ hk raw E' hE'' => ?_⟩
  let S := q.family r E' κ raw
  have h₂ := h₀ κ hk raw E' ⟨hE''.1,hE''.2.trans h₁⟩
  refine ⟨h₂,fun e he n => ?_⟩
  obtain ⟨ht,gv,hl⟩ := hg e ⟨he.1,he.2.trans hE''.2⟩
  have h₃ := (h₂.start e he).2.2
  have ha := q.anchor _ ⟨he.1,hl.2.trans hE.2⟩
  have hm : past p e ≤ q.endL e :=
    (past_bounds p h.order e).2.le.trans (ha.prepared.2.2.2.2.1.trans ha.larger.1).le
  have hi : |q.A e (past p e)| ≤ p.d :=
    (ha.range _ (left_mem_Icc.mpr hm)).1.le.trans q.inside.2.le
  have h₄ := RegularStart.bounds (S := S) (fun i => (h₃ i).2.1) hk hδ (h.resize r) gv hr.1 hi n
  exact ⟨h₄,ht S (fun i => (h₃ i).1.construction) n h₄⟩


theorem ForceSupply.compared (hv : ForceSupply p l K D) (hD : 400 ≤ D)
    (hB : 1 ≤ p.B) (hs : Sections p) (ha : Admissible p.R) (hm : SectionMargins p K) :
    ∃ C₀ > 0, ∃ c > 0, ∃ q : ChartPlan p C₀, q.enlargement K ∧
      ∃ κ : ℕ → Critical, ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ E ∈ Ioc 0 q.E,
        ∀ raw E', E' ∈ Ioc 0 E → let S := q.family r E' κ raw
          SectionCore {p with r := r} K S ∧ ComparedCharts {p with r := r} q.c q.M c S := by
  obtain ⟨b,C,M,h,h₁⟩ := hv
  have hc := le_mul_of_one_le_left h.exponent_pos.le (show 1 ≤ D by linarith)
  have hu := h.uniform_steps hB hc h₁
  obtain ⟨E,hE,c,hd,R,hR,ρ,hρ,A,u,t,h₂,hq⟩ := hs.scalar_choice ha h.order hB
    (zero_lt_one.trans_le h.alg.1) hm
  obtain ⟨q,ht,hy,he⟩ := hu.plan h.toCutDomain hB (mul_pos (by norm_num) (Real.exp_pos _))
    hE.1 hd hR hρ h₂
  obtain ⟨κ,hκ⟩ := hs.section_core h.order h.length h.alg ha
  refine ⟨_,h.exponent_pos.trans_le hc,_,h.exponent_pos,q,fun hf S hE' hy' hu' =>
    hq hf S (hE'.trans ht) (hy'.trans hy) (hu'.trans he),κ,?_⟩
  filter_upwards [q.comparison h hs le_rfl (mul_le_mul_of_nonneg_right hD h.exponent_pos.le)
    hB h₁,hκ] with r hr hk
  obtain ⟨ε,hε,hε'⟩ := hr
  refine ⟨ε,hε,fun raw E' hE' => ?_⟩
  have h₃ := hk (q.family r E' κ raw) rfl ⟨hE'.1,(hE'.2.trans hε.2).trans_lt q.small.2⟩
  refine ⟨h₃,hε' κ ?_ raw E' hE'⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,h₄⟩ := h₃
  exact fun n => (h₄ n).1.data


end FoldManifolds
