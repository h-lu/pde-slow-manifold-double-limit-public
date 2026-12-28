module
public import Solution.Prefix.Backward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All trial quantifiers and a common isolation radius in the finite costs
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {l n k : ℕ} {K b C η e E₀ C₀ : ℝ} {S : Family} {d : Bounds}

/-- Only estimates for the selected construction are needed. All trial data
are quantified after the constants, including the common isolation radius. -/
structure SelectedBounds (p : Data) (e E₀ : ℝ) (d : Bounds) (S : Family) : Prop where
  scalar : ∃ M, Homogeneous p e M (past p e) (S.endA e) (S.A e)
  smooth : ∀ t ∈ Icc (past p e) 0, ContDiffAt ℝ ∞ p.R.f (S.A e t,clock p e t,e)
  graph : ∀ n, FrozenGraph p n d (S.crit n)
  construction : ∀ n, Construction p n e (S.A e) (S.crit n) (S.m e n)
  start : ∀ n, StarterBounds p S n e E₀
  tail : ∀ n, TailBounds p n e E₀ (S.m e n)
  compare : ∀ n, PrefixComparison p S n e E₀

theorem SelectedBounds.of_selection (hs : Selection p S) (he : e ∈ Ioc 0 S.ε₀)
    (hg : ∀ n, FrozenGraph p n d (S.crit n))
    (hf : ∀ t ∈ Icc (past p e) 0, ContDiffAt ℝ ∞ p.R.f (S.A e t,clock p e t,e)) :
    SelectedBounds p e (Real.exp (S.C₀/e)) d S := by
  obtain ⟨_,⟨_,_,_,h⟩,M,_,h'⟩ := hs
  have hp := (h e he).2
  have ha := h' e he
  exact ⟨⟨M,ha.1⟩,hf,hg,fun n => (ha.2 n).2,fun n => (hp n).1,
    fun n => (hp n).2.2.1,fun n => (hp n).2.2.2⟩

theorem SelectedBounds.trial_cost (hs : SelectedBounds p e E₀ d S)
    (hh : 1/2 < p.h) (hL : 0 < p.L) (hχ : Cutoff p.χ) (hd : 0 < p.d) (hb : 0 < p.b)
    (he : 0 < e) (hE : 0 ≤ E₀) (hη : EntranceGap p d η)
    (hn : 0 < n) {A : ℝ → ℝ} (ha : entryRoot p e (A 0)) (ho : ScalarOrbit p e (past p e) 0 A)
    {m m' : Frame} (hm : Trial p n e η A m) (hk : n ≤ k) (hm' : Trial p k e η A m') :
    PrefixCost p n e E₀ m m' := by
  obtain ⟨_,h₀⟩ := hs.scalar
  have hu := h₀.backward hs.smooth ha ho (left_mem_Icc.mpr (past_bounds p hh e).2.le)
  have h := hm.agree hn ((hs.construction n).change_orbit hu) (hs.graph n)
    hh hL hχ hd he hb hη
  have h' := hm'.agree (hn.trans_le hk) ((hs.construction k).change_orbit hu) (hs.graph k)
    hh hL hχ hd he hb hη
  exact SamePrefixes.cost hn hk hE hh hb he h h' hm (hs.start n) (hs.start k)
    (hs.tail n) (hs.compare n) (hs.compare k)

theorem eventual_entrance_gap (h : ub p < 0) (hd : |ub p| < d.A) :
    ∃ η > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), EntranceGap {p with r := r} d η := by
  obtain ⟨η,hη,hη'⟩ := exists_between (lt_min (sub_pos.mpr hd) (neg_pos.mpr h))
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hη'
  refine ⟨η,hη,?_⟩
  have ht : Tendsto (fun r : ℝ => ub p + η + d.C*(2*r)^2) (𝓝[>] 0) (𝓝 (ub p+η)) := by
    have hc : Continuous (fun r : ℝ => ub p + η + d.C*(2*r)^2) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  filter_upwards [ht.eventually (gt_mem_nhds (by linarith : ub p + η < 0))] with r hr
  exact ⟨show |ub p|+η ≤ d.A by linarith,hr.le⟩

theorem UniformSteps.finite_costs {M : ℝ} (hs : UniformSteps p C₀ M)
    (hh : 1/2 < p.h) (hL : 0 < p.L) (hχ : Cutoff p.χ) (hd : 0 < p.d) (hb : 0 < p.b)
    (hB : 1 ≤ p.B) (hC : 0 < C₀) (hM : 0 < M) (hu : ub p < 0) (ha : |ub p| < d.A)
    (hf : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∃ S, SelectedBounds {p with r := r} e (Real.exp (C₀/e)) d S) :
    FiniteCosts p := by
  obtain ⟨η,hη,hg⟩ := eventual_entrance_gap hu ha
  refine ⟨hB,C₀,hC,M,hM,η,hη,1,zero_lt_one,?_⟩
  filter_upwards [hf,hg] with r hr hg'
  filter_upwards [hs,hr,self_mem_nhdsWithin] with e he hf' he'
  obtain ⟨S,hS⟩ := hf'
  refine ⟨he.1,fun n hn => ⟨(he.2 r n).1 1,(he.2 r n).2.2,?_⟩⟩
  intro A hA ho m hm k hk m' hm'
  exact hS.trial_cost hh hL hχ hd hb he' (Real.exp_pos _).le hg' hn hA ho hm hk hm'


end FoldManifolds

