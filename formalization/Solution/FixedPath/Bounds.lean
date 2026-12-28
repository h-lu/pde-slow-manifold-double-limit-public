module
public import Solution.FixedPath.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two scale comparison for fixed bands and the top-order obstruction
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}

theorem PassageFamily.rank_lower (h : PassageFamily p C S) (hb : 0 < p.b) (hr : 0 < p.r)
    (hs : s ≤ p.h) (he : e ∈ Ioc 0 S.ε₀) (hn : 0 < n) (i : Comparison) :
    omissionConstant p s * rankRate p s n ≤ rankError p S s e n i ∧
    omissionConstant p s * rankRate p s n ≤ totalError p S s e n i := by
  obtain ⟨_,_,_,_,hm⟩ := h.local_graph
  obtain ⟨K,hk,_,_,hB,_⟩ := h.fixed e he
  have hv := fun m => (hm e he m).1.healthy hr hk (hB m).2
  exact omission_both hr hs hn (hm _ he n).1 (hm _ he pde).1 (hm _ he pde).2
    (hv _) (hv _) (h.selection.1.healthy hb hr _) (h.selection.1.omission hr hn) i

theorem FixedPaired.upper (h : FixedPaired j₀ B₀ R₀ S) (hB : 0 < B₀)
    (hs : s ∈ Icc (-p.h) p.h) :
    ∃ c C, UpperComparison (chosen p B₀ R₀) S s c C := by
  let p' := chosen p B₀ R₀
  have hB' : 0 < p'.B := hB
  have hs' : s ≤ p'.h := hs.2
  have hr : 0 < p'.r := h.radius.1
  have hb : 0 < p'.b := q.domain.entry
  have hh : 1/2 < p'.h := q.domain.order
  have ht := h.passage
  have hz := ht.selection.1.healthy hb hr pde
  obtain ⟨D,hD,h₁⟩ := h.rank_upper
  obtain ⟨E,hE,h₂⟩ := h.pair.arc_rates hs' (fun n _ he => (h.bounded he n).2)
  let M := 1+|(p'.B*(p'.h-s))⁻¹|
  let L := lowAllowance z R₀
  have hM : 0 < M := by unfold M; positivity
  have hL : 0 < L := lowAllowance_pos z h.radius.1
  let C := D+E+L*M
  have hc : 0 < C := by unfold C; positivity
  have hd : D ≤ C := by unfold C; linarith [mul_pos hL hM]
  have he' : E ≤ C := by unfold C; linarith [mul_pos hL hM]
  have h₃ (e) (he : e ∈ Ioc 0 S.ε₀) (n) :
      totalError p' S s e n .fromEntry ≤ totalError p' S s e n .arcs :=
    hd_le_matched hs' (h.bounded he n).2 hz
  have he₁ (e) (he : e ∈ Ioc 0 S.ε₀) : e ∈ Ioc (0:ℝ) 1 :=
    ⟨he.1,he.2.trans (by linarith [ht.selection.1.2.1.2])⟩
  have hw (e) (he : e ∈ Ioc 0 S.ε₀) :
      totalError p' S s e pde .whole ≤ L*rankRate p' s (J p' e)+E*delay p' e :=
    (hd_triangle hs' (h.bounded he pde).1 (h.bounded he pde).2 _).trans
      (add_le_add (h.low_distance he hs pde) ((h₃ _ he _).trans (h₂ _ he).1))
  refine ⟨omissionConstant p' s,C,omissionConstant_pos hr s,hc,fun e he n hn i => ?_,
    h₃,fun e he => ?_,fun e he hlt => ?_,fun e he n hn => ?_⟩
  · have hl := ht.rank_lower hb hr hs' he hn i
    exact ⟨hl.1,(h₁ e he s hs n hn i).trans (mul_le_mul_of_nonneg_right hd
      (rankRate_pos p' _ hn).le),hl.2⟩
  · have hv := h₂ e he
    have h₀ := delay_nonneg p' he.1.le
    refine ⟨hv.1.trans (mul_le_mul_of_nonneg_right he' h₀),fun n hn =>
      (hv.2 n).trans ?_⟩
    rw [mul_add,add_comm (C*_)]
    exact add_le_add ((h₁ e he s hs n hn _).trans
      (mul_le_mul_of_nonneg_right hd (rankRate_pos p' _ hn).le))
      (mul_le_mul_of_nonneg_right he' h₀)
  · refine (hw e he).trans ?_
    have hi : rankRate p' s (J p' e) ≤ M*delay p' e :=
      (rankRate_J hh hB' hlt (he₁ e he)).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) (delay_nonneg _ he.1.le))
    unfold C
    linarith only [mul_le_mul_of_nonneg_left hi hL.le,mul_nonneg hD.le (delay_nonneg p' he.1.le)]
  · have hi : rankRate p' s (J p' e) ≤ M*(delay p' e+rankRate p' s n) :=
      weak_factor hh hB' hs' (he₁ e he) hn
    refine (hd_triangle hs' (h.bounded he n).1 (h.bounded he pde).1 _).trans
      ((add_le_add (h₁ e he s hs n hn .whole) (hw e he)).trans ?_)
    unfold C
    linarith only [mul_le_mul_of_nonneg_left hi hL.le,mul_nonneg hD.le (delay_nonneg p' he.1.le),
      mul_nonneg hE.le (rankRate_pos p' s hn).le]

theorem FixedPaired.partB (h : FixedPaired j₀ B₀ R₀ S) (hB : 0 < B₀)
    (hc : 0 < c₁) (hd : 0 < c₂)
    (hf : ∀ e ∈ Ioc 0 S.ε₀, IntrinsicWitness (chosen p B₀ R₀) S c₁ e)
    (hg : ∀ e ∈ Ioc 0 S.ε₀, TopWitness (chosen p B₀ R₀) S c₂ e) :
    PartB (chosen p B₀ R₀) S := by
  let p' := chosen p B₀ R₀
  have hs : SeparatedFamily p' q.K S c₁ c₂ :=
    ⟨h.passage,q.domain.entry,h.radius.1,hc,hd,hf,hg⟩
  have hz := h.passage.selection.1.healthy hs.bpos hs.radius
  have hh : 1/2 < p'.h := q.domain.order
  refine ⟨fun n => ⟨hz _,fun e he => h.bounded he n⟩,fun s ht => ?_⟩
  obtain ⟨c,C,hu⟩ := h.upper hB ht
  have hr := hs.rates ht hu
  exact ⟨hr,hr.set_limits hh h.small hz (fun i _ n e he => hs.points_healthy he i n)
    (h.pair.inner hh hB ht.2 h.passage),hr.vanishing hh ht.2⟩

namespace FixedPaths
variable (h : FixedPaths j₀ B₀ R₀ S)
include h

theorem top_point (he : e ∈ Ioc 0 S.ε₀) (hj : J (chosen p B₀ R₀) e ≤ j) :
    ∃ w ∈ manifold (chosen p B₀ R₀) pde (S.m e pde),
      bMean w = clock p e (3*j₀.a/e) ∧ w.snd j = R₀/4 := by
  let p' := chosen p B₀ R₀
  let f := S.m e pde
  let t := 3*j₀.a/e
  have hp : 0 < p'.r := h.radius.1
  have hw := (omitted_mem hp j).2
  have h₀ := zero_mem_ballN pde hp
  have ht : 0 ≤ t := div_nonneg (by linarith [j₀.age]) he.1.le
  have hs := (h.paths e he pde).ends
  have hi : t ≤ f.τ (omitted p' j) := (hs _ hw).late
  have hi' : t ≤ f.τ 0 := (hs _ h₀).late
  obtain ⟨_,hl⟩ := h.passage.local_passage he pde
  have hv : t ∈ Icc 0 (horizon p' e) := ⟨ht,hi.trans (hl.time hw).2.le⟩
  obtain ⟨_,_,hh⟩ := h.passage.selection.2.2
  obtain ⟨ha,hc⟩ := (hh e he).2 pde
  have hx := hc.2 (par t (omitted p' j)) ⟨hv,hw.1,hw.2.trans (by linarith)⟩
  have hx' := hc.2 (par t 0) ⟨hv,zero_mem_ballN pde (by positivity)⟩
  refine ⟨_,fixed_mem hw ⟨ht,hi⟩,hx.mean,?_⟩
  have hy := hx.single_row hx' hj
  have hj' := (J_pos p' e).trans_le hj
  have hT : t ≤ S.endA e := hi'.trans_eq ha.1
  rw [(ha.2.2 t ⟨ht,hT⟩).2,pt_snd,flat_apply,ite_eq_right hj'.ne',zero_add] at hy
  exact hy

theorem top_separated (he : e ∈ Ioc 0 S.ε₀) :
    ∃ w ∈ manifold (chosen p B₀ R₀) pde (S.m e pde),
      ∀ w' ∈ reached (chosen p B₀ R₀) pde (S.m e pde), topGap j₀.a R₀ ≤ ‖w-w'‖ := by
  obtain ⟨j,hj,hh⟩ := growing_row p q.domain.length (show 0 < R₀/8 from by
    have := h.radius.1; positivity) (ageCost p q.l q.b q.C j₀.a) (J (chosen p B₀ R₀) e)
  obtain ⟨w,hw,hc,hi⟩ := h.top_point he hj
  refine ⟨w,hw,fun w' hw' => ?_⟩
  obtain ⟨x,hx,s,rfl⟩ := mem_iUnion₂.mp hw'
  obtain ⟨u,hf⟩ := (h.paths e he pde).arcs _ hx
  have ht := hf.positive_start.trans_le hf.third
  exact hf.separate_high hc hh hi ⟨mul_nonneg s.property.1 ht.le,
    (mul_le_of_le_one_left ht.le s.property.2).trans hf.exit.2.le⟩

end FixedPaths

theorem FixedPaired.top (h : FixedPaired j₀ B₀ R₀ S) :
    ∃ c > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), TopWitness (chosen p B₀ R₀) S c e := by
  have hc := half_pos (topGap_pos j₀.age h.radius.1)
  refine ⟨_,hc,?_⟩
  filter_upwards [Ioc_mem_nhdsGT h.small,h.pair.to_singular h.small q.domain.order hc] with e he hh
  obtain ⟨w,hw,h₀⟩ := h.top_separated he
  refine ⟨w,hw,fun w' hw' => ?_⟩
  obtain ⟨v,hv,hl⟩ := hh _ _ hw'
  rw [norm_sub_rev] at hl
  linarith only [hl,h₀ _ hv,norm_sub_le_norm_sub_add_norm_sub w w' v]


end FoldManifolds
