module
public import Solution.TopOrder.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A point of the full chart uniformly separated from every reached arc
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

def topGap (a r : ℝ) := min a (r/8)

theorem topGap_pos (ha : 0 < a) (hr : 0 < r) : 0 < topGap a r :=
  lt_min ha (by positivity)

theorem Flight.separate_high (h : Flight z a r D₀ ι e n Y t u)
    (hw : bMean w = clock p e (3*a/e)) (hj : ageCost p q.l q.b q.C a < FoldManifolds.q p j*(R₀/8))
    (hv : w.snd j = R₀/4) (hs : s ∈ Icc 0 u) :
    topGap a R₀ ≤ ‖w-Y s‖ := by
  refine le_trans ?_ (WithLp.norm_snd_le _ _)
  rw [slow_sub]
  by_cases h' : a ≤ e*s
  · have hh := h.smooth q.domain h.age hs h' j
    have ht : |(Y s).snd j| < R₀/8 :=
      lt_of_mul_lt_mul_left (hh.trans_lt hj) (q_pos p j).le
    refine (min_le_right _ _).trans (le_trans ?_ (coord_le _ j))
    rw [lp.coeFn_sub,Pi.sub_apply,hv]
    exact le_trans (by linarith [(abs_lt.mp ht).2]) (le_abs_self _)
  · refine (min_le_left _ _).trans (le_trans ?_ (coord_le _ 0))
    rw [lp.coeFn_sub,Pi.sub_apply,show w.snd 0 = _ from hw,
      show (Y s).snd 0 = _ from h.clock _ hs,clock,clock,mul_div_cancel₀ _ h.rate.ne']
    exact le_trans (by linarith [h.age]) (neg_le_abs _)

namespace ControlledPaths
variable (h : ControlledPaths j₀ B₀ R₀ S)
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

end ControlledPaths

end FoldManifolds

