module
public import Solution.Reduced.Local
public import Solution.Passage.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Critical families for the fixed sections, the local limits and the prescribed entrance
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ} {h L : ℝ} {R : Reaction}

theorem Sections.section_core (hs : Sections p) (hh : 1/2 < p.h) (hL : 0 < p.L)
    (hK : AlgebraBound p K) (hR : Admissible p.R) :
    ∃ k : ℕ → Critical, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ S : Family, S.crit = k →
      S.ε₀ ∈ Ioo 0 (1/16) → SectionCore {p with r := r} K S := by
  obtain ⟨q,Y,hY,hf,r₀,hr,k,hk⟩ := hs.singular hh hL hK hR
  obtain ⟨_,_,_,hu,h₁,h₂,_⟩ := hs
  refine ⟨k,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hr] with r hr' S he hE
  exact ⟨scale_of_order_length _ hh hL,hE,hu,h₁,h₂,q,Y,hY,hf,he.symm ▸ hk _ hr'⟩

theorem local_core {D : ℝ} (hh : 1/2 < h) (hL : 0 < L) (hR : Admissible R)
    (χ : ℝ → ℝ) (hD : 0 < D) :
    ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)),
      (∀ B r, Sections ⟨h,L,R,χ,D,s.1,s.2,B,r⟩) ∧
      ∃ q, ∃ k : ℕ → Critical, ∀ᶠ r in 𝓝[>] (0:ℝ),
        (∀ B n, Singular ⟨h,L,R,χ,D,s.1,s.2,B,r⟩ n q (k n)) ∧
        ∀ B, ∀ S : Family, S.crit = k → S.ε₀ ∈ Ioo 0 (1/16) →
          Core ⟨h,L,R,χ,D,s.1,s.2,B,r⟩ S := by
  filter_upwards [local_singular hh hL hR χ hD] with s hs
  obtain ⟨hsec,q,r₀,hr,k,hk⟩ := hs
  refine ⟨hsec,q,k,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hr] with r hr'
  refine ⟨fun B => hk B r hr',fun B S he hE => ?_⟩
  obtain ⟨_,_,_,hu,h₁,h₂,_⟩ := hsec B r
  exact ⟨scale_of_order_length _ hh hL,hE,hu,h₁,h₂,q,he.symm ▸ hk B r hr'⟩

theorem prescribed_core (hh : 1/2 < h) (hL : 0 < L) (hR : Admissible R) :
    ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)),
      ∃ k : ℕ → Critical, ∃ E ∈ Ioo (0:ℝ) (1/16), ∃ C > 0,
      ∃ A : ℝ → ℝ → ℝ, ∃ u : ℝ → ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ),
        let p : Data := ⟨h,L,R,0,0,s.1,s.2,0,r⟩
        (∀ S : Family, S.crit = k → S.ε₀ ∈ Ioc 0 E →
          Core p S ∧ ∀ n, healthy (singularSet p n (S.crit n))) ∧
        ∀ e ∈ Ioc 0 E, Homogeneous p e C 0 (u e) (A e) := by
  filter_upwards [local_core hh hL hR 0 zero_lt_one,prescribed_homogeneous hR h hL] with s hs ha
  obtain ⟨hc,_,k,hk⟩ := hs
  obtain ⟨C,hC,hb⟩ := ha
  obtain ⟨E,hE,he⟩ := short_parameter hb
  choose! A u hu using he
  refine ⟨k,E,hE,C,hC,A,u,?_⟩
  filter_upwards [hk,self_mem_nhdsWithin] with r hr hr'
  refine ⟨fun S hS h₀ => ?_,fun e ht => hu e ht r⟩
  have hh' := hr.2 0 S hS ⟨h₀.1,h₀.2.trans_lt hE.2⟩
  exact ⟨hh',hh'.healthy (hc 0 r).1 hr'⟩


end FoldManifolds

