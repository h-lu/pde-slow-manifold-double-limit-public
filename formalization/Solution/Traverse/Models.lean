module
public import Solution.Traverse.Critical
public import Solution.Recovery.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choice of the branch before the cutoff exponent and entrance radius
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K B r R c C δ t : ℝ} {d : FrozenPlan p K}
  {h : BranchPlan d} {κ : ℕ → Critical} {S : Family} {n : ℕ} {w : W}

structure PreparedModel (p : Data) where
  l : ℕ
  K : ℝ
  b : ℝ
  C : ℝ
  M : ℝ
  domain : ForceJets p l K b C M
  reaction : Admissible p.R
  block : FrozenPlan p K
  branch : BranchPlan block
  R : ℝ
  small : ℝ
  large : ℝ
  δ : ℝ
  κ : ℕ → Critical
  series : CriticalSeries branch R small large δ κ

def LocalModel (p : Data) := ∃ q : PreparedModel p, q.branch.A ≤ q.block.Y

theorem frozen_local_model {l : ℕ} {b M : ℝ} (f : FrozenPlan p K) (hd : 0 < p.d)
    (hR : Admissible p.R)
    (h : ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)), CutDomain (resection p s) l K b M) :
    ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)), LocalModel (resection p s) := by
  have h₁ := eventual_sections hR f.length hd p.h p.χ p.B p.r
  have h₂ := eventual_sections hR f.length (lt_min f.apos f.ypos) p.h p.χ p.B p.r
  have hv : ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)), s.1 < f.V :=
    ((nhdsGT_basis _).prod (nhdsGT_basis _)).eventually_iff.mpr
      ⟨(f.V,f.V),⟨f.vpos,f.vpos⟩,fun _ hs => hs.1.2⟩
  filter_upwards [h₁,h₂,hv,h] with a h₁ h₂ hb hc
  have ha : max |ub (resection p a)| a.2 < min f.A f.Y := h₂.2.2.1
  let e := f.rebase a h₁ (lt_min_iff.mp ha).1 hb
  obtain ⟨z⟩ := e.zeroPlan
  obtain ⟨g⟩ := z.fold hR
  obtain ⟨u,hu⟩ := g.branch ha (min_le_left _ _)
  obtain ⟨r,c,C,δ,κ,hκ⟩ := u.critical_series
  obtain ⟨C',M',hf⟩ := hc.more_jets
  exact ⟨⟨l,K,b,C',M',hf,hR,e,u,r,c,C,δ,κ,hκ⟩,hu.le.trans (min_le_right _ _)⟩

theorem prepared_models {h L : ℝ} {R : Reaction} {χ : ℝ → ℝ}
    (hh : 1/2 < h) (hL : 0 < L) (hR : Admissible R) (hχ : Cutoff χ) :
    ∀ᶠ D in 𝓝[>] (0:ℝ), ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)),
      LocalModel ⟨h,L,R,χ,D,s.1,s.2,0,0⟩ := by
  obtain ⟨l,K,b,C,hn⟩ := local_domains hh hL hR hχ
  filter_upwards [hn] with D hD
  obtain ⟨s,hs,hc⟩ := ((eventual_sections hR hL hD.1 h χ 0 0).and hD.2).exists
  obtain ⟨_,_,_,_,h₀⟩ := hs.sectionBox
  obtain ⟨f⟩ := h₀.plan hh hL hc.alg
  exact frozen_local_model f hD.1 hR hD.2

namespace PreparedModel
variable (q : PreparedModel p) {C₀ : ℝ}

def cost := mixedExponent p q.l q.b q.C

theorem positive : 0 < q.cost := q.domain.exponent_pos

theorem input (hC : 400*q.cost ≤ C₀) (hb : 1 ≤ B) (hB : (10*C₀+1)/deltaH p ≤ B) :
    PlanInput {p with B := B} q.l q.K q.b q.C q.M q.cost C₀ q.κ :=
  ⟨q.domain.exponent B,q.block.tests.sections,q.reaction,
    (mixedExponent_rank p B q.l q.b q.C).le,hC,hb,hB,q.series.input B⟩

theorem local_plan (hC : 400*q.cost ≤ C₀) :
    ∀ᶠ B in atTop, 1 ≤ B ∧ PlanInput {p with B := B} q.l q.K q.b q.C q.M q.cost C₀ q.κ ∧
      Nonempty (ChartPlan {p with B := B} C₀) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((10*C₀+1)/deltaH p),
    q.domain.large_exponent q.block.tests.sections q.reaction
      (show mixedExponent p q.l q.b q.C ≤ C₀ by change q.cost ≤ _; linarith [q.positive])]
    with B h₁ h₂ h₃
  exact ⟨h₁,q.input hC h₁ h₂,h₃.2⟩

end PreparedModel

end FoldManifolds

