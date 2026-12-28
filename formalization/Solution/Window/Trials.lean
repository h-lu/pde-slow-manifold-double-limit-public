module
public import Solution.JetSum.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identification of every finite trial by elliptic isolation and trajectory uniqueness
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H N R c C₀ : ℝ} {S : Family}
variable {a W t δ : ℝ} {k : Critical} {A : ℝ → ℝ} {m m' : Frame}

theorem Trial.isolated_start (ht : Trial p n e (δ/2) A m) (hd : RootDomain p δ)
    (hg : EntranceData p n k) : Starter p n e A k m := by
  intro w hw hl
  obtain ⟨hz,hs,hc,he,_⟩ := ht.1 w hw hl
  exact ⟨hz,pt_ext (sub_eq_iff_eq_add.mp (hd.trial hg hw (hd.small_label hw) he hc)) hs⟩

theorem Trial.identify (ht : Trial p n e (δ/2) A m) (hn : 0 < n)
    (h : CutDomain p l K b C) (hd : RootDomain p δ) (hg : EntranceData p n k)
    (he : 0 < e) (hc : Construction p n e A k m') :
    SamePrefixes p n e m m' := by
  have hs (w : W) (hw : w ∈ ballN n (2*p.r)) (hl : low p e w = w) :=
    (ht.isolated_start hd hg).agree hc.1 h.order h.length h.cutoff h.scale he.le hw hl
  have hp (x : D) (hx : x ∈ cylinder n (horizon p e) (2*p.r)) :=
    ht.prefix_agree hn hx (hc.2 _ hx) (hs _ (low_mem hx.2 _ _) (low_idem _ _ _))
  refine ⟨hs,?_,hp⟩
  intro x hx
  rw [(ht.2 x hx).2.1,(hc.2 _ hx).finite hn hx,hp x hx n (observation_mem h.order h.entry he hx.1)]
  rfl

theorem ChartPlan.anchor_smooth (q : ChartPlan p C₀) (h : CutDomain p l K b C)
    (he : e ∈ Ioc 0 q.E) (he' : e ∈ Ioc 0 p.b) (ht : t ∈ Icc (past p e) 0) :
    ContDiffAt ℝ ∞ p.R.f (q.A e t,clock p e t,e) := by
  have ha := q.anchor _ he
  have hu : 0 < q.endL e := ha.prepared.2.2.2.2.1.trans ha.larger.1
  have hh := (ha.range t ⟨ht.1,ht.2.trans hu.le⟩).1.trans q.inside.2
  have hl : 0 ≤ last p e := div_nonneg (mul_nonneg (by norm_num) h.entry.le) he'.1.le
  have hf := clock_le p h.order he' ⟨ht.1,ht.2.trans hl⟩
  have h₀ := h.entry
  have hd := h.scale
  have hm := (le_mul_of_one_le_left (by positivity : 0 ≤ 2*p.b+2*p.d) h.alg.1).trans h.margin.le
  refine (h.budget.2.2.1 _ ?_).1
  rw [mem_closedBall_zero_iff,Prod.norm_mk,Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos he'.1]
  exact max_le (by linarith) (max_le (by linarith) (by linarith [he'.2]))

theorem AnalyticCharts.trial (q : AnalyticCharts p l K b C M a W c S)
    (he : e ∈ Ioc 0 S.ε₀) (hd : RootDomain p δ) (hg : ∀ n, EntranceData p n (S.crit n))
    (hs : ∀ t ∈ Icc (past p e) 0, ContDiffAt ℝ ∞ p.R.f (S.A e t,clock p e t,e))
    (hn : 0 < n) (ha : entryRoot p e (A 0)) (ho : ScalarOrbit p e (past p e) 0 A)
    (ht : Trial p n e (δ/2) A m) (hj : n ≤ j) (ht' : Trial p j e (δ/2) A m') :
    PrefixCost p n e (Real.exp (S.C₀/e)) m m' := by
  obtain ⟨_,h₀,h₁⟩ := q.start _ he
  have hu := h₀.backward hs ha ho (left_mem_Icc.mpr (past_bounds p q.force.order e).2.le)
  have h := q.force.toCutDomain
  have h₂ := ht.identify hn h hd (hg n) he.1 ((h₁ n).1.construction.change_orbit hu)
  have h₃ := ht'.identify (hn.trans_le hj) h hd (hg j) he.1 ((h₁ j).1.construction.change_orbit hu)
  exact SamePrefixes.cost hn hj (Real.exp_pos _).le h.order h.entry he.1 h₂ h₃ ht
    (h₁ n).2.2 (h₁ j).2.2 (q.tail he n) (q.through _ he n).2 (q.through _ he j).2

end FoldManifolds

