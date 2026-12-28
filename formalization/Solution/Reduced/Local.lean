module
public import Solution.Reduced.Singular
public import Solution.Scalar.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing the fluctuation radius before shrinking the two local sections
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ}

def resection (p : Data) (s : ℝ × ℝ) : Data := {p with b := s.1, ρ := s.2}

namespace FrozenPlan
variable (d : FrozenPlan p K) (s : ℝ × ℝ)

def rebase (hs : Sections (resection p s)) (ha : max |ub (resection p s)| s.2 < d.A)
    (hv : s.1 < d.V) : FrozenPlan (resection p s) K := by
  refine ⟨d.order,d.length,d.alg,d.A₂,d.V₂,d.L,d.b,?_,d.A,d.V,ha,hv,d.range,d.A₁,d.V₁,d.hA,d.hV,
    d.R,⟨d.ext.fast,d.ext.slow,d.ext.values⟩,d.θ,d.fix,d.Y,d.Z,d.M,d.r,d.ypos,d.zpos,d.fast,d.slow,
    d.strict,fun n => ?_⟩
  · exact ⟨hs,ha.trans (d.aroom.trans d.hA),hv.trans (d.vroom.trans d.hV),d.tests.rate,
      d.tests.gap,d.tests.box⟩
  · have h := d.history n
    have hg := h.range
    refine ⟨h.open_set,h.convex,⟨⟨hg.pos,hg.low,hg.high⟩,hg.last⟩,h.lip,fun x hx => ?_,
      h.jets,h.small⟩
    have hf := h.force x hx
    exact ⟨hf.radius,hf.lip,⟨hf.gap.pos,hf.gap.low,hf.gap.high⟩,hf.cont,hf.size,hf.high,hf.bound⟩

include d in
theorem local_family (hd : 0 < p.d) (hR : Admissible p.R) :
    ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)),
      let p' := resection p s
      Sections p' ∧ ∃ q, ∃ r₀ > 0, ∃ k : ℕ → Critical, ∀ r ∈ Ioc 0 r₀, ∀ n,
        Singular {p' with r := r} n q (k n) := by
  have h₁ := eventual_sections hR d.length hd p.h p.χ p.B p.r
  have h₂ := eventual_sections hR d.length (lt_min d.apos d.ypos) p.h p.χ p.B p.r
  have hv : ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)), s.1 < d.V :=
    ((nhdsGT_basis _).prod (nhdsGT_basis _)).eventually_iff.mpr
      ⟨(d.V,d.V),⟨d.vpos,d.vpos⟩,fun _ hs => hs.1.2⟩
  filter_upwards [h₁,h₂,hv] with a h₁ h₂ hb
  have ha : max |ub (resection p a)| a.2 < min d.A d.Y := h₂.2.2.1
  let e := d.rebase a h₁ (lt_min_iff.mp ha).1 hb
  obtain ⟨z⟩ := e.zeroPlan
  obtain ⟨f⟩ := z.fold hR
  obtain ⟨g,hg⟩ := f.branch ha (min_le_left _ _)
  exact ⟨h₁,g.frozen_family (hg.le.trans (min_le_right _ _))⟩

end FrozenPlan

theorem local_singular {h L D : ℝ} {R : Reaction} (hh : 1/2 < h) (hL : 0 < L)
    (hR : Admissible R) (χ : ℝ → ℝ) (hD : 0 < D) :
    ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)),
      (∀ B r, Sections ⟨h,L,R,χ,D,s.1,s.2,B,r⟩) ∧
      ∃ q, ∃ r₀ > 0, ∃ k : ℕ → Critical, ∀ B, ∀ r ∈ Ioc 0 r₀, ∀ n,
        Singular ⟨h,L,R,χ,D,s.1,s.2,B,r⟩ n q (k n) := by
  obtain ⟨s,hs⟩ := (eventual_sections hR hL hD h χ 0 0).exists
  obtain ⟨_,_,_,_,h₀⟩ := hs.sectionBox
  obtain ⟨d⟩ := h₀.plan hh hL (algebraBound _ hh hL)
  filter_upwards [d.local_family hD hR] with a ha
  obtain ⟨hsec,q,r₀,hr,k,hk⟩ := ha
  exact ⟨fun _ _ => hsec,q,r₀,hr,k,fun _ => hk⟩


end FoldManifolds
