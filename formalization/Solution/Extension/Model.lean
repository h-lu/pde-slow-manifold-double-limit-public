module
public import Solution.Extension.Eligibility
public import Solution.Window.Representatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A smooth auxiliary problem at the prescribed sections, scale and exponent
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {K A V L a v u t s e E₀ B C D r δ : ℝ}
  {b : ℝ → ℝ} {R : Reaction} {x y : BoxPoint} {w z : E} {f g : Scalar}
variable {Y Z G : Path} {τ σ c H η D₀ : ℝ} {m m' : Frame} {P₀ : ℝ → ℝ}
  {k : Critical} {d : Bounds} {S : Family} {w₀ w₁ : W} {x₀ : FoldManifolds.D}
variable {Y₀ : ℝ} {u₀ v₀ y₀ : X} {h₀ : FrozenPlan p K}

structure FixedModel (p : Data) (K : ℝ) where
  R : Reaction
  model : PreparedModel (viaReaction p R)
  algebra : model.K = K
  A : ℝ
  V : ℝ
  E₀ : ℝ
  common : CommonRange p R K A V E₀
    (model.branch.box model.small model.large) model.block.Y
  costs : FiniteCosts (viaReaction p R)

theorem Available.fixed_model (h : Available p) (hh : 1/2 < p.h) (hL : 0 < p.L)
    (ha : AlgebraBound p K) : Nonempty (FixedModel p K) := by
  obtain ⟨hs,hr,hc⟩ := h.original hh hL
  obtain ⟨E₀,h₀⟩ := hr.box hh hL hs.1
  obtain ⟨_,_,_,_,hb⟩ := hs.sectionBox
  obtain ⟨d⟩ := hb.plan hh hL ha
  obtain ⟨R,hR⟩ := h₀.extend ha d.tests h.1
  let f := d.extendReaction hR h₀
  obtain ⟨z⟩ := f.zeroPlan
  obtain ⟨g⟩ := z.fold hR.admissible
  obtain ⟨u,_⟩ := g.branch f.upper le_rfl
  obtain ⟨r,c,C,δ,κ,hκ⟩ := u.critical_series
  obtain ⟨l,hl⟩ := exists_nat_gt p.h
  let B := K*(2*p.b+2*p.d)+1
  have hB : 0 < B := by
    have hK := d.kpos
    have hd := h₀.radius
    have h₁ := h₀.entry
    unfold B
    positivity
  obtain ⟨M,hM⟩ := SmoothOnBox.budget (R := R)
    (fun _ _ => ⟨hR.fast.contDiffAt,hR.slow.contDiffAt⟩) hB (l+1)
  have hd : CutDomain (viaReaction p R) l K B M :=
    ⟨hh,hL,ha,hl.le,hM,h₀.cutoff,h₀.radius,h₀.entry,lt_add_one _⟩
  obtain ⟨C',M',hf⟩ := hd.more_jets
  exact ⟨R,⟨l,K,B,C',M',hf,hR.admissible,f,u,r,c,C,δ,κ,hκ⟩,rfl,d.A₂,d.V₂,E₀,
    d.commonRange hR h₀ u c C,hR.finite_costs h₀ d.tests ha hc⟩

namespace FixedModel
variable (q : FixedModel p K)

include q in
theorem first : 1 ≤ p.B := q.costs.1

theorem original (hr : r ∈ Ioc 0 q.model.R) (hS : S.crit = q.model.κ)
    (he : S.ε₀ ∈ Ioo 0 (1/16)) : SectionCore {p with r := r} K S := by
  refine (q.common.resize r).core q.model.block.ypos he ?_
  rw [hS]
  exact q.model.series.singular r hr

theorem transfers (hr : r ∈ Ioc 0 q.model.R) (hS : S.crit = q.model.κ)
    (hp : PassageFamily {viaReaction p q.R with r := r} q.model.K S)
    (ht : ∀ e ∈ Ioc 0 S.ε₀, ∀ s ∈ Icc (past p e) (S.endA e), |S.A e s| ≤ p.d) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), PassageFamily {p with r := r} K (S.narrow E) ∧
      Tracking {p with r := r} (S.narrow E) := by
  obtain ⟨L,b,hs⟩ := q.common.box
  have ha := q.common.actual
  have h := q.common.extension
  have hg := (h.resize r).tracking (ha.resize r) hp (l := q.model.l) (β := q.model.b)
    (C := q.model.C) (M := q.model.M)
    ⟨q.model.domain.toCutDomain.resize r,q.model.domain.extra,q.model.domain.radial⟩
    (hs.resize r) hr.1
  filter_upwards [hg,eventually_smaller (h.entry ha hs),Ioc_mem_nhdsGT ha.time.1,
    Ioc_mem_nhdsGT hp.selection.1.2.1.1] with E h₁ h₂ h₃ h₄
  have hn := hp.narrow h₄
  rw [q.algebra] at hn
  exact ⟨(h.resize r).family (ha.resize r) (hs.resize r) h₃.2 h₂
    (fun e he => ht e (Ioc_subset_Ioc_right h₄.2 he))
    (q.original hr hS hn.selection.1.2.1) hn,h₁⟩

end FixedModel

end FoldManifolds
