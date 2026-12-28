module
public import Solution.Raw.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The initial layer and fold delay at the prescribed entrance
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
variable {m₂ : Raw} {v₁ : D}

theorem translated_distance (h : k₀.red w₀ 0 = atBase p w₀) :
    ‖translated p k₀ e w₀-incoming k₀ w₀ 0‖ = |ai p e-ub p| := by
  rw [translated,incoming,h,pt_sub,sub_self,add_sub_cancel_left,pt_fast_norm,norm_flat]

def RawIntrinsic (p : Data) (S : Family) (c e : ℝ) :=
  LowerPoint p (tube p pde (S.raw e pde)) (singularSet p pde (S.crit pde)) (c*delay p e)

namespace RawSeries
variable (h : RawSeries j₀ R₀ δ M C S)
include h

theorem singular_pair {j₁ : ComparisonPlan j₀} (ht : j₁.tube R₀) :
    ∃ D > 0, ∀ᶠ E₀ in 𝓝[>] (0:ℝ), ∀ e ∈ Ioc 0 E₀, ∀ s ≤ p.h,
      hd p s (tube {p with r := R₀} pde (S.raw e pde))
        (singularSet {p with r := R₀} pde (S.crit pde)) ≤ D * delay p e := by
  refine ⟨z.arcPrice (j₁.price C) j₁.c,z.arcPrice_pos _ (j₁.price_pos h.positive),?_⟩
  filter_upwards [Ioc_mem_nhdsGT h.size.1,eventually_smaller (j₁.small_times C)] with E₀ hE hh
    e he s hs
  obtain ⟨he',hs'⟩ := hh _ he
  have hi := Ioc_subset_Ioc_right hE.2 he
  rw [h.union hi,h.crit]
  refine hd_of_pairing (p := {p with r := R₀}) hs
    (mul_nonneg (z.arcPrice_pos _ (j₁.price_pos h.positive)).le (delay_nonneg p he.1.le))
    (fun w hw => ?_)
  obtain ⟨u,hf⟩ := h.path hi hw
  obtain ⟨hr,hl⟩ := ht _ _ hw
  have hb : ‖rawPath (S.raw e pde) w 0-incoming (q.κ pde) w 0‖ ≤ C*e := by
    rw [h.start hi hw,translated_distance hr.reduced.2.2.1]
    exact (h.times _ hi).2.hom.2.1
  exact (j₁.start hf hr hl h.positive hb he').pairing hs'

theorem covers (he : e ∈ Ioc 0 S.ε₀) :
    CoversStrip q R₀ C e (tube {p with r := R₀} pde (S.raw e pde)) := by
  intro w hw
  have hw' : w ∈ ballN pde R₀ := ⟨hw.1,hw.2.trans (half_lt_self h.radius.1)⟩
  obtain ⟨u,hf⟩ := h.path he hw'
  obtain ⟨g,ha⟩ := h.times e he
  have hi := (j₀.small _ g.step).2.1.trans hf.third
  refine ⟨_,_,_,_,hf.toMovingFields,hi.trans hf.exit.2.le,?_,?_,fun t ht =>
    tube_point (p := {p with r := R₀}) hw' (Icc_subset_Icc_right hi ht)⟩
  · rw [h.start he hw']; rfl
  rw [h.start he hw',translated,pt_fst,baseField,add_sub_cancel_left,norm_flat]
  exact ha.hom.2.1

theorem intrinsic_lower (ha : q.branch.A ≤ q.block.Y) (he : e ∈ Ioc 0 S.ε₀)
    (hs : s ∈ Icc (-p.h) p.h) (hi : RawIntrinsic {p with r := R₀} S c e) :
    c*delay p e ≤ hd p s (tube {p with r := R₀} pde (S.raw e pde))
      (singularSet {p with r := R₀} pde (S.crit pde)) := by
  obtain ⟨w,hw,hh⟩ := hi
  rw [hd_comm]
  refine hd_lower hs.2 ((h.core ha).healthy q.domain.entry h.radius.1 pde) (h.bounded he pde)
    hw (fun v hv => ?_)
  rw [norm_sub_rev,← obs_sub p hs.2]
  exact (hh v hv).trans (norm_obs_mono _ hs.1 hs.2 _)

end RawSeries

theorem PreparedModel.prescribed_witness (q : PreparedModel p) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {δ M C : ℝ} {S : Family} {z : Corridor q} {j₀ : PathBounds z},
      RawSeries j₀ r δ M C S → ∃ c > 0, ∀ᶠ e in 𝓝[>] (0:ℝ),
        RawIntrinsic {p with r := r} S c e := by
  by_cases hβ : exponent p = 2/3
  · obtain ⟨L,hL,hi⟩ := q.separate_flat
    obtain ⟨d,hd,hh⟩ := q.homogeneous_delay
    filter_upwards [hi] with r hr δ M C S z j₀ h
    refine ⟨_,mul_pos hL hd,?_⟩
    filter_upwards [hh,Ioc_mem_nhdsGT h.size.1] with e he he'
    have hA := (h.times e he').2.hom
    have hl := he _ h.positive _ le_rfl _ _ hA
    have h₁ := h.anchor he' pde
    have hm := tube_point (p := {p with r := r}) (m₂ := S.raw e pde)
      (zero_mem_ballN pde h.radius.1)
      (show S.endA e ∈ Icc 0 ((S.raw e pde).exit 0) from ⟨hA.2.2.2.1.1,h₁.1.ge⟩)
    rw [h₁.2 _ (right_mem_Icc.mpr hA.2.2.2.1.1)] at hm
    refine ⟨_,hm,fun w hw => ?_⟩
    rw [h.crit] at hw
    change L*d*delay p e ≤ ‖obs p (-p.h) (flatPair _ _ - w)‖
    rw [delay,hβ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl hL.le).trans (hr p.B _ hw _ _)
  have ha : ¬ Affine p := fun h => hβ (by rw [exponent,βh,ite_eq_left h,min_eq_right (by norm_num)])
  have hh : p.h < 2/3 := by
    by_contra! hi
    exact hβ (by rw [exponent,βh,ite_eq_right ha,min_eq_right (le_min hi (by norm_num))])
  have heq : exponent p = p.h := by
    rw [exponent,βh,ite_eq_right ha,min_eq_left (show p.h ≤ 1 by linarith),min_eq_left hh.le]
  filter_upwards [q.initial_wave ha,q.feet] with r hr hf δ M C S z j₀ h
  obtain ⟨v⟩ := hr
  obtain ⟨c,hc',hl⟩ := v.lower (by linarith) C
  refine ⟨c,hc',?_⟩
  filter_upwards [Ioc_mem_nhdsGT h.size.1,hl] with e he ht
  unfold RawIntrinsic
  rw [h.crit,show delay {p with r := r} e = e^p.h from show delay p e = e^p.h by rw [delay,heq]]
  exact ht _ _ (h.covers he) (hf p.B)

end FoldManifolds

