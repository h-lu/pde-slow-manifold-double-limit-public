module
public import Solution.Frozen.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One choice of scalar margins and history domains for every projection
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K A V L : ℝ} {b : ℝ → ℝ}

structure FrozenPlan (p : Data) (K : ℝ) where
  order : 1/2 < p.h
  length : 0 < p.L
  alg : AlgebraBound p K
  A₂ : ℝ
  V₂ : ℝ
  L : ℝ
  b : ℝ → ℝ
  tests : SectionBox p A₂ V₂ L b
  A : ℝ
  V : ℝ
  upper : max |ub p| p.ρ < A
  vertical : p.b < V
  range : ∀ a ∈ Icc (-A) A, |b a| < V
  A₁ : ℝ
  V₁ : ℝ
  hA : A₁ < A₂
  hV : V₁ < V₂
  R : Reaction
  ext : ZeroExtension p A₁ V₁ R
  θ : ℝ → ℝ
  fix : ∀ a, |a| ≤ A → θ a = a
  Y : ℝ
  Z : ℝ
  M : ℝ
  r : ℝ
  ypos : 0 < Y
  zpos : 0 < Z
  fast : A + K*Y < A₁
  slow : V + K*Z < V₁
  strict : pastGraphBound Y (μ p 1/5) r M * Z < Y
  history : ∀ n, SmoothPast p Y r (μ p 1/5) M (slowPatch V₁ Z) (frozenForce p R θ n)

theorem SectionBox.plan (h : SectionBox p A V L b)
    (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K) :
    Nonempty (FrozenPlan p K) := by
  have hb : ContinuousOn (fun a => |b a|) (Icc (-A) A) :=
    fun a ha => (h.box a ha).2.1.continuousAt.abs.continuousWithinAt
  obtain ⟨c,hc,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (neg_le_self h.apos.le)) hb
  obtain ⟨U,hU,hU'⟩ := exists_between (max_lt h.vertical (h.box _ hc).1)
  obtain ⟨V₁,hv,hv'⟩ := exists_between hU'
  obtain ⟨D,hD,hD'⟩ := exists_between h.upper
  obtain ⟨B,hB,hB'⟩ := exists_between hD'
  obtain ⟨A₁,ha₁,ha'⟩ := exists_between hB'
  have hu := (le_max_left _ _).trans_lt hU
  have h₀ := (h.sections.1.trans hu).trans hv
  have hd := (h.sections.2.1.trans_le (le_max_right _ _)).trans hD
  obtain ⟨θ,hθ⟩ := exists_saturation hd hB
  obtain ⟨R,he⟩ := h.extend ((hd.trans hB).trans ha₁) ha' h₀ hv'
  obtain ⟨M,_,r,_,hr⟩ := h.uniform_history hh hL ha he hθ ha₁ ha'.le hv'.le h₀
  have hf : ∀ᶠ Y in 𝓝 (0:ℝ), D+K*Y < A₁ :=
    (continuous_const.add (continuous_const.mul continuous_id') :
      Continuous (fun Y => D+K*Y)).continuousAt.eventually
        (gt_mem_nhds (by simpa using hB.trans ha₁))
  obtain ⟨Y,hY,hp,hf⟩ := (hr.and ((show ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds hf))).exists
  have hp' : 0 < Y := hp
  have hs : ∀ᶠ Z in 𝓝 (0:ℝ), U+K*Z < V₁ :=
    (continuous_const.add (continuous_const.mul continuous_id') :
      Continuous (fun Z => U+K*Z)).continuousAt.eventually (gt_mem_nhds (by simpa using hv))
  have ht : ∀ᶠ Z in 𝓝 (0:ℝ), pastGraphBound Y (μ p 1/5) r M * Z < Y :=
    (continuous_const.mul continuous_id' :
      Continuous (fun Z => pastGraphBound Y (μ p 1/5) r M * Z)).continuousAt.eventually
        (gt_mem_nhds (by simpa using hp'))
  obtain ⟨Z,hZ,hz,hs,ht⟩ := (hY.and ((show ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (hs.and ht)))).exists
  have hsub := Icc_subset_Icc (neg_le_neg hD'.le) hD'.le
  exact ⟨hh,hL,ha,A,V,L,b,h,D,U,hD,hu,fun _ hx =>
    (hm (hsub hx)).trans_lt ((le_max_right _ _).trans_lt hU),
    A₁,V₁,ha',hv',R,he,θ,hθ.fix,Y,Z,M,r,hp',hz,hf,hs,ht,hZ⟩

end FoldManifolds
