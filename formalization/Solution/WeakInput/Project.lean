module
public import Solution.WeakInput.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Norms of projected labels and slow readings
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}
variable {k₀ z z' : ℕ} {G₀ : ℕ → Path} {U V₀ D₀ C₀ c a₀ : ℝ}
  {f' : Frame} {ν : ℕ → ℝ} {x₀ f₀ : ℝ → X} {y₀ : X}
variable {v₀ v₁ : W} {Y₁ Y₂ : E} {D₁ D₂ D₃ D₄ : ℝ}

def labelDist (p : Data) (i : ℝ) (m : ℕ) (v w : W) :=
  ‖lower p i (ext (clip m v - clip m w))‖

def slowDist (p : Data) (i : ℝ) (m : ℕ) (x y : X) :=
  ‖P m (lower p i (x-y))‖

theorem slowDist_tri (hi : i ≤ p.h) (m : ℕ) (x y z : X) :
    slowDist p i m x z ≤ slowDist p i m x y + slowDist p i m y z := by
  unfold slowDist
  simp only [lower_sub _ hi,P_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem slowDist_comm (hi : i ≤ p.h) (m : ℕ) (x y : X) :
    slowDist p i m x y = slowDist p i m y x := by
  simp only [slowDist,lower_sub _ hi,P_sub]
  exact norm_sub_rev _ _

theorem slowDist_le (_hi : i ≤ p.h) (m : ℕ) (Y Z : E) :
    slowDist p i m Y.snd Z.snd ≤ ‖obs p i (Y-Z)‖ :=
  (norm_P_le _ _).trans (WithLp.norm_snd_le _ (obs p i (Y-Z)))

theorem labelDist_le (hi : i ≤ p.h) (m : ℕ) (v w : W) :
    labelDist p i m v w ≤ ‖v-w‖ := by
  rw [labelDist,← clip_sub]
  exact (lower_ext_clip hi _ _).trans ((norm_lower_le _ hi _).trans_eq (norm_ext _))

theorem labelDist_mono (hi : i ≤ p.h) (hk : 0 < k₀) (hkm : k₀ ≤ m) (v w : W) :
    labelDist p i k₀ v w ≤ labelDist p i m v w := by
  have hh := lower_ext_clip hi k₀ (clip m v-clip m w)
  rwa [clip_sub,clip_nest hk hkm,clip_nest hk hkm] at hh

theorem slowDist_inverse {y₁ : X} (hi : i ≤ p.h) (hv : clip m v = v) (hw : clip m w = w)
    (h : ‖lower p i ((y₀-y₁) - ext (v-w))‖ ≤ 1/2 * ‖lower p i (ext (v-w))‖) :
    ‖lower p i (ext (v-w))‖ ≤ 2*slowDist p i m y₀ (y₁) := by
  have hh := (norm_P_le m _).trans h
  rw [lower_sub _ hi,P_sub,← lower_P _ hi (ext (v-w)),← ext_clip,clip_sub,hv,hw] at hh
  let x := P m (lower p i (y₀-y₁))
  have ht := norm_le_norm_sub_add (lower p i (ext (v-w))) x
  rw [norm_sub_rev] at ht
  unfold slowDist
  unfold x at ht
  linarith only [ht,hh]

end FoldManifolds
