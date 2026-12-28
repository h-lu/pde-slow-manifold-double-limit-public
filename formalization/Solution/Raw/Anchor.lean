module
public import Solution.Raw.Finite
public import Solution.Launch.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One common scalar anchor for the prescribed entrance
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

structure RawAnchor (p : Data) (e C t : ℝ) (φ : ℝ → ℝ) : Prop where
  hom : Homogeneous p e C 0 t φ
  range : ∀ s ∈ Icc 0 t, |φ s| ≤ p.d

theorem RawStage.anchor (h : RawStage j₀ R₀ δ M e)
    (ha : RawAnchor p e C t φ) (n : ℕ) :
    (freeRaw q e n).exit 0 = t ∧
    ∀ s ∈ Icc 0 t, rawPath (freeRaw q e n) 0 s = pt (flat (φ s)) (flat (clock p e s)) := by
  have hs := ha.hom.2.2.1
  obtain ⟨hi,ht,hu,hd⟩ := ha.hom.2.2.2
  have ht' := h.last_bound (Ioo_subset_Icc_self ⟨ht,hu⟩)
  have ho : ScalarOrbit {p with r := R₀} e 0 t φ := fun _ hv => (hd _ hv).1
  have hf : EqOn (bare p n e 0 (φ 0) (q.κ n) 0) (scalarLift φ) (Icc 0 t) :=
    h.stamp.flat (q.domain.withRadius R₀) (h.data n) h.radius.1 ho ht' ha.range
  rw [hs] at hf
  have hb (s : ℝ) (hv : s ∈ Icc 0 t) :
      rawPath (freeRaw q e n) 0 s = pt (flat (φ s)) (flat (clock p e s)) := by
    rw [freeRaw,raw_eq _ _ _ (Icc_subset_Icc_right ht'.2 hv),hf hv,
      scalarLift,meanPath,pt_add,add_zero,zero_add]
  have he (s : ℝ) (hv : s ∈ Icc 0 t) :
      (aMean ∘ rawPath (freeRaw q e n) 0) s = φ s := by
    rw [Function.comp_apply,hb _ hv,aMean,pt_fst,flat_apply,ite_eq_left rfl]
  have hfirst : First (aMean ∘ rawPath (freeRaw q e n) 0) 0 t p.ρ :=
    ⟨hi.1,(he t (right_mem_Icc.mpr ht.le)).trans hi.2.1,
      fun _ hv => (he _ (Ico_subset_Icc_self hv)).trans_lt (hi.2.2 _ hv)⟩
  exact ⟨hfirst.hit_eq,hb⟩

structure RawSeries (j₀ : PathBounds z) (R₀ δ M C : ℝ) (S : Family) : Prop extends
    RawGate j₀ R₀ δ M where
  positive : 0 < C
  size : S.ε₀ ∈ Ioo 0 (1/16)
  crit : S.crit = q.κ
  raw : S.raw = freeRaw q
  times : ∀ e ∈ Ioc 0 S.ε₀, RawStage j₀ R₀ δ M e ∧ RawAnchor p e C (S.endA e) (S.A e)

theorem RawSeries.narrow (h : RawSeries j₀ R₀ δ M C S) (hE : E₀ ∈ Ioc 0 S.ε₀) :
    RawSeries j₀ R₀ δ M C (S.narrow E₀) :=
  ⟨h.toRawGate,h.positive,⟨hE.1,hE.2.trans_lt h.size.2⟩,h.crit,h.raw,
    fun e he => h.times e (Ioc_subset_Ioc_right hE.2 he)⟩

theorem RawGate.series (h : RawGate j₀ R₀ δ M) :
    ∃ C S, RawSeries j₀ R₀ δ M C S := by
  obtain ⟨R,hR,C,hC,r,_,ht⟩ := q.block.tests.sections.passages q.reaction
    q.block.tests.sections.2.2.1
  have hi : ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ A t, RawStage j₀ R₀ δ M e ∧ RawAnchor p e C t A := by
    filter_upwards [ht,Ioc_mem_nhdsGT q.domain.entry,Ioc_mem_nhdsGT zero_lt_one,
      Ioc_mem_nhdsGT j₀.time,tiny_mul C (half_pos j₀.radius)] with e hp he he' he'' hδ
    obtain ⟨A,t,u,hA⟩ := hp 0 (right_mem_Icc.mpr (neg_nonpos.mpr (sq_nonneg e)))
    refine ⟨A,t,⟨h,⟨he,he'.2,(past_bounds p q.domain.order e).2.le,le_rfl⟩,he'',
      hA.prepared.2.1.trans hδ.le⟩,hA.prepared,fun _ hs => ?_⟩
    exact ((hA.range _ (Icc_subset_Icc_right hA.larger.1.le hs)).1.trans hR.2).le
  obtain ⟨E,hE,hE'⟩ := ((show ∀ᶠ E in 𝓝[>] (0:ℝ), E ∈ Ioo 0 (1/16) from
    Ioo_mem_nhdsGT (by norm_num)).and (eventually_smaller hi)).exists
  choose! A t hh using hE'
  exact ⟨C,⟨E,C,q.κ,A,t,initialCharts p q.κ A,freeRaw q⟩,h,hC,hE,rfl,rfl,hh⟩

end FoldManifolds

