module
public import Solution.Germ.Times
public import Solution.Tangent.Iterations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation of two arbitrarily large finite planes rules out every uniform limit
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

def sampledColumns (m : ℕ → Raw) (F : ℕ → W → ℝ) (n : ℕ) (w : W) : Col :=
  fderiv ℝ (lift n (m n).flow) (par (F n w) (clip n w))

def SampleTimes (m : ℕ → Raw) (F : ℕ → W → ℝ) (t H r : ℝ) :=
  ∀ n w, ‖w‖ < r → F n w ∈ Ioc 0 ((m n).exit (clip n w)) ∧ |F n w-t| ≤ H*‖w‖

def FiniteTurns (m : ℕ → Raw) (T : ℝ) :=
  ∀ t ∈ Ioc 0 T, ∀ H > 0, ∀ r > 0, ∀ F, SampleTimes m F t H r →
    ∀ i : ℕ, 0 < i → ∃ n ≥ i, ∃ w, ‖w‖ < r ∧
      turns (sampledColumns m F i w) (sampledColumns m F n w) (1/2)

theorem FiniteTurns.nonuniform {m : ℕ → Raw} {F : ℕ → W → ℝ}
    (h : FiniteTurns m T) (ht : t ∈ Ioc 0 T) (hH : 0 < H) (hr : 0 < r)
    (hR : r ≤ R) (hf : SampleTimes m F t H r) :
    Nonuniform (fun n w => rawProjection n (m n) (F n w) w) R := by
  rintro ⟨g,hg⟩
  obtain ⟨k,hk⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hg (1/4) (by norm_num))
  obtain ⟨n,hn,w,hw,hs⟩ := h t ht H hH r hr F hf (k+1) (by omega)
  have hw' := mem_ball_zero_iff.mpr (hw.trans_le hR)
  have hi := hk (k+1) (by omega) w hw'
  have hj := hk n (by omega) w hw'
  have hl : 1-1/2 < ‖rawProjection (k+1) (m (k+1)) (F (k+1) w) w -
      rawProjection n (m n) (F n w) w‖ := hs.gap_lower
  rw [← dist_eq_norm] at hl
  linarith only [hl,dist_triangle_left (rawProjection (k+1) (m (k+1)) (F (k+1) w) w)
    (rawProjection n (m n) (F n w) w) (g w),hi,hj]

theorem RawSeries.nonuniform (h : RawSeries j₀ R₀ δ M C S) (he : e ∈ Ioc 0 S.ε₀)
    (hf : FiniteTurns (S.raw e) (S.endA e)) : RawNonuniform {p with r := R₀} S e := by
  constructor
  · intro t ht R hR
    obtain ⟨r,hr,hg⟩ := h.neighborhood he ht hR
    refine ⟨r,hr,hg,hf.nonuniform (Ioo_subset_Ioc_self ht) one_pos hr.1 le_rfl ?_⟩
    intro n w hw
    exact ⟨⟨ht.1,(hg n w hw).le⟩,by simp⟩
  intro α ha R hR
  obtain ⟨t,ht,hg⟩ := raw_flat_time h he ha
  obtain ⟨H,hH,r,hr,hh⟩ := h.slips he
  refine hf.nonuniform ht hH (lt_min hr.1 hR.1) (min_le_right _ _) ?_
  intro n w hw
  have hw' := clip_mem_ballN n (lt_min_iff.mp hw).1
  have hv := hh n _ hw' α ha
  rw [hg] at hv
  exact ⟨(((h.passage he n).2.2.2.1 _ ⟨hw'.1,hw'.2.trans_le hr.2⟩).2.2.2.1 _ ha).1,
    hv.trans (mul_le_mul_of_nonneg_left (norm_clip_le n w) hH.le)⟩

end FoldManifolds

