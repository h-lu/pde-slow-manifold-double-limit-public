module
public import Solution.Raw.Sheet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform smallness for unshifted observation times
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

theorem ForceJets.withRadius (h : ForceJets p l K b C M) (R : ℝ) :
    ForceJets {p with r := R} l K b C M := ⟨h.toCutDomain.resize R,h.extra,h.radial⟩

theorem translated_lip (hd : RootDomain p δ) (hg : EntranceData p n k₀)
    (hw : w₀ ∈ ballN n (2*p.r)) (hv : w₁ ∈ ballN n (2*p.r)) (e : ℝ) :
    ‖translated p k₀ e w₀ - translated p k₀ e w₁‖ ≤ (rootLip p+1)*‖w₀-w₁‖ := by
  have hi := hd.seed_lip hg hw hv (s := p.h) ⟨by linarith [hd.order],le_rfl⟩ e 0
  rw [obs_self,lower_self,norm_ext,seed_sub] at hi
  rwa [translated_sub]

theorem translated_start (hd : RootDomain p δ) (hg : EntranceData p n k₀)
    (hw : w₀ ∈ ballN n (2*p.r)) (e : ℝ) :
    ‖translated p k₀ e w₀-rootState p‖ ≤ (rootLip p+1)*‖w₀‖ + |ai p e-ub p| := by
  have hi := translated_lip hd hg hw (zero_mem_ballN _ (by linarith [hd.radius])) e
  rw [sub_zero] at hi
  refine (norm_sub_le_norm_sub_add_norm_sub _ (translated p k₀ e 0) _).trans
    (add_le_add hi (le_of_eq ?_))
  rw [translated_zero hg,rootState,pt_sub,sub_self,pt_fast_norm,
    ← show flat (ai p e - ub p) = flat (ai p e)-flat (ub p) from flatLI.map_sub (ai p e) (ub p),norm_flat]

def freeRaw (q : PreparedModel p) (e : ℝ) (n : ℕ) := uncorrected p n e (q.κ n)

structure RawGate (j₀ : PathBounds z) (R₀ δ M : ℝ) : Prop where
  radius : R₀ ∈ Ioc 0 q.R
  stable : RootStability {p with r := R₀} δ M
  launch : (rootLip p+1)*(2*R₀) ≤ j₀.β/2

structure RawStage (j₀ : PathBounds z) (R₀ δ M e : ℝ) : Prop extends RawGate j₀ R₀ δ M where
  time : LaunchTime p e 0
  step : e ∈ Ioc 0 j₀.E₀
  initial : |ai p e-ub p| ≤ j₀.β/2

theorem PathBounds.raw_gate (j₀ : PathBounds z) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ᶠ R₀ in 𝓝[>] (0:ℝ), RawGate j₀ R₀ δ M := by
  obtain ⟨δ,hδ,M,hM,hr⟩ := q.block.tests.sections.root_stability
    q.domain.order q.domain.length q.domain.alg
  refine ⟨δ,hδ,M,hM,?_⟩
  filter_upwards [hr,Ioc_mem_nhdsGT q.series.radius,tiny_mul ((rootLip p+1)*2)
    (half_pos j₀.radius)] with R₀ h hR hβ
  rw [mul_assoc] at hβ
  exact ⟨hR,h,hβ.le⟩

namespace RawStage
variable (h : RawStage j₀ R₀ δ M e)
include h

theorem data (n : ℕ) : EntranceData {p with r := R₀} n (q.κ n) :=
  (q.series.singular _ h.radius n).1.data

theorem stamp : LaunchTime {p with r := R₀} e 0 :=
  ⟨h.time.small,h.time.one,h.time.start⟩

theorem rate : 0 < e := h.step.1

theorem extend (hw : ‖w₀‖ < 2*R₀) (n : ℕ) :
    Extended p n e 0 (horizon p e) (rawPath (freeRaw q e n) w₀-meanPath p e) := by
  have hi := testEnd_mem q.domain.entry h.rate
  have hh := right_mem_Icc.mpr (hi.1.trans hi.2).le
  exact (h.stamp.raw_extended (q.domain.withRadius R₀) (h.data n) hw).restrict
    le_rfl hh.1 (q.domain.horizon_steps h.rate hh).2

theorem starts (hw : w₀ ∈ ballN n (2*R₀)) :
    rawPath (freeRaw q e n) w₀ 0 = translated p (q.κ n) e w₀ :=
  h.stamp.raw_initial (q.domain.withRadius R₀) (h.data n) hw

theorem arcs (hw : w₀ ∈ ballN n (2*R₀)) :
    ∃ u, Flight z j₀.a j₀.r j₀.D₀ j₀.width e n (rawPath (freeRaw q e n) w₀)
      ((freeRaw q e n).exit w₀) u := by
  obtain ⟨_,_,hf⟩ := j₀.small _ h.step
  have hh : 0 < rootLip p+1 := by
    have hi : 1 ≤ rootLip p := h.stable.lip
    linarith
  have hs : ‖rawPath (freeRaw q e n) w₀ 0-rootState p‖ ≤ j₀.β := by
    rw [h.starts hw]
    exact (translated_start h.stable.toRootDomain (h.data n) hw e).trans
      ((add_le_add ((mul_le_mul_of_nonneg_left hw.2.le hh.le).trans h.toRawGate.launch)
        h.initial).trans_eq (add_halves _))
  obtain ⟨t,u,hy⟩ := hf n _ (h.extend hw.2 n) hs
  have ht : (freeRaw q e n).exit w₀ = t := hy.first.hit_eq
  rw [ht]
  exact ⟨u,hy⟩

end RawStage

end FoldManifolds
