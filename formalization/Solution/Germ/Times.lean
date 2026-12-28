module
public import Solution.Germ.Secants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common neighborhood for interior times and quantitative control of level times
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

theorem raw_flat_time (h : RawSeries j₀ R₀ δ M C S) (he : e ∈ Ioc 0 S.ε₀)
    (ha : α ∈ Icc 0 p.ρ) :
    ∃ t ∈ Ioc 0 (S.endA e), ∀ n, (S.raw e n).hit 0 α = t := by
  have hh (n : ℕ) : (S.raw e n).hit 0 α ∈ Ioc 0 (S.endA e) ∧
      First (S.A e) 0 ((S.raw e n).hit 0 α) α := by
    have hi := ((h.passage he n).2.2.2.1 _ (zero_mem_ballN n h.radius.1)).2.2.2.1 α ha
    obtain ⟨ht,hf⟩ := hi
    rw [(h.anchor he n).1] at ht
    have hv (v) (hx : v ∈ Icc 0 ((S.raw e n).hit 0 α)) :
        (aMean ∘ rawPath (S.raw e n) 0) v = S.A e v := by
      rw [Function.comp_apply,(h.anchor he n).2 _ (Icc_subset_Icc_right ht.2 hx),
        aMean,pt_fst,flat_apply,ite_eq_left rfl]
    refine ⟨ht,hf.1,(hv _ (right_mem_Icc.mpr ht.1.le)).symm.trans hf.2.1,fun u hu => ?_⟩
    exact (hv u (Ico_subset_Icc_self hu)).symm.trans_lt (hf.2.2 u hu)
  exact ⟨_,(hh pde).1,fun n => (hh n).2.unique (hh pde).2⟩

namespace RawSeries
variable (h : RawSeries j₀ R₀ δ M C S)
include h

theorem slips (he : e ∈ Ioc 0 S.ε₀) :
    ∃ H > 0, ∃ R ∈ Ioc 0 R₀, ∀ n, ∀ w ∈ ballN n R, ∀ α ∈ Icc 0 p.ρ,
      |(S.raw e n).hit w α-(S.raw e n).hit 0 α| ≤ H * ‖w‖ := by
  obtain ⟨D,hD,hd⟩ := j₀.stage.local_bound
  obtain ⟨R,hR,hr⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc 0 R₀ from
    Ioc_mem_nhdsGT h.radius.1).and (tiny_mul (rootLip p+1) hD)).exists
  have hc : 0 < offsetGain z j₀.c j₀.H := j₀.stage.gains.2.2.1
  have hg : 1 ≤ rootLip p := h.stable.lip
  have hp : 0 < rootLip p+1 := by linarith
  have ht := he.1
  refine ⟨offsetGain z j₀.c j₀.H*(rootLip p+1)/e,by positivity,R,hR,?_⟩
  intro n w hw α ha
  by_cases hz : w = 0
  · simp [hz]
  have h₀ := zero_mem_ballN n h.radius.1
  have h₁ : w ∈ ballN n R₀ := ⟨hw.1,hw.2.trans_le hR.2⟩
  obtain ⟨u,hu⟩ := h.path he h₀
  obtain ⟨u',hu'⟩ := h.path he h₁
  have hv := ((h.passage he n).2.2.2.1 _ h₀).2.2.2.1 α ha
  have hv' := ((h.passage he n).2.2.2.1 _ h₁).2.2.2.1 α ha
  have hΔ : (rootLip p+1)*‖w‖ ∈ Ioc 0 D :=
    ⟨mul_pos hp (norm_pos_iff.mpr hz),(mul_le_mul_of_nonneg_left hw.2.le hp.le).trans hr.le⟩
  have g := (h.times _ he).1
  have hi : FlightPair z j₀.a j₀.r j₀.D₀ j₀.width e n n _ _ _ _ _ _ p.h ((rootLip p+1)*‖w‖) :=
    ⟨hu,hu',hu.toMovingFields,hu'.toMovingFields,.refl n,⟨by linarith [q.domain.order],le_rfl⟩,
      by rw [obs_self,h.start he h₀,h.start he h₁,norm_sub_rev]
         have hl := translated_lip h.stable.toRootDomain (g.data n) (g.big h₁) (g.big h₀) e
         rw [sub_zero] at hl
         exact hl,Or.inl rfl⟩
  have hx := (hi.level j₀.stage (j₀.small _ g.step).1 (hd _ hΔ) j₀.negative
    (Ioc_subset_Icc_self hv.1) (Ioc_subset_Icc_self hv'.1) (ha.1.trans_eq hv.2.2.1.symm)
    (hv.2.2.1.trans hv'.2.2.1.symm)).2
  rw [abs_mul,abs_of_pos he.1,← mul_assoc] at hx
  rw [div_mul_eq_mul_div,le_div_iff₀ he.1,mul_comm]
  exact hx

theorem neighborhood (he : e ∈ Ioc 0 S.ε₀) (ht : t ∈ Ioo 0 (S.endA e)) (hR : 0 < R) :
    ∃ r ∈ Ioc 0 (min R R₀), ∀ n w, ‖w‖ < r → t < (S.raw e n).exit (clip n w) := by
  obtain ⟨H,hH,D,hD,hu⟩ := h.slips he
  obtain ⟨r,hr,hs⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc 0 (min R D) from
    Ioc_mem_nhdsGT (lt_min hR hD.1)).and (tiny_mul H (sub_pos.mpr ht.2))).exists
  refine ⟨r,⟨hr.1,hr.2.trans (min_le_min_left _ hD.2)⟩,fun n w hw => ?_⟩
  have hi := clip_mem_ballN n (hw.trans_le (hr.2.trans (min_le_right _ _)))
  have hh := hu n _ hi p.ρ ⟨q.block.tests.sections.2.1.le,le_rfl⟩
  have hf (v) (hv : v ∈ ballN n R₀) : (S.raw e n).hit v p.ρ = (S.raw e n).exit v :=
    (((h.passage he n).2.2.2.1 _ hv).2.2.2.1 p.ρ
      ⟨q.block.tests.sections.2.1.le,le_rfl⟩).2.unique
      ((h.passage he n).2.2.2.1 _ hv).2.2.1.2
  rw [hf _ ⟨hi.1,hi.2.trans_le hD.2⟩,hf _ (zero_mem_ballN n h.radius.1),
    (h.anchor he n).1] at hh
  linarith only [(abs_le.mp hh).1,hs,mul_le_mul_of_nonneg_left
    ((norm_clip_le n w).trans hw.le) hH.le]

end RawSeries

end FoldManifolds
