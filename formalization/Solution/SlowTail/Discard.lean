module
public import Solution.SlowTail.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Effect of discarding arbitrary high labels at the physical entrance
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

theorem Construction.at_prefix (hc : Construction p n e A k f)
    (hh : 1/2 < p.h) (hb : 0 < p.b) (he : 0 < e)
    (hw : w ∈ ballN n (2*p.r)) (hm : J p e ≤ m)
    (ht : t ∈ Icc 0 (horizon p e)) :
    f.ψ (par t (clip m w)) = meanPath p e t + prefixPath p e f (par t w) m t := by
  have h₁ := hc.2 (par t w) ⟨ht,hw⟩
  have h₂ := hc.2 (par t (clip m w)) ⟨ht,clip_further hw m⟩
  rw [h₁.clipped h₂ hm (le_refl m) (observation_mem hh hb he ht)]
  exact h₂.supported ((J_pos p e).trans_le hm) (clip_idem _ _)

def entrySlow (f : Frame) (w : W) := (f.ψ (par 0 w)).snd

theorem Construction.discard (hc : Construction p n e A k f) (g : CutDomain p l K b C)
    (he : e ∈ Ioc 0 p.b) (hE : 0 ≤ E₀) (hs : OneStep p n e E₀ c)
    (hw : w ∈ ballN n (2*p.r)) (hi : i ∈ Icc (-p.h) p.h)
    (hm : J p e ≤ m) (hk : 0 < k₀) (hkm : 2*k₀ ≤ m) :
    ‖P k₀ (lower p i (entrySlow f w - entrySlow f (clip m w)))‖ ≤
      tailPrice p l b C e E₀ * (m:ℝ)^(i-p.h-2)*‖w‖ := by
  have ht : (0:ℝ) ∈ Icc 0 (horizon p e) :=
    ⟨le_rfl,by have := g.entry; have := he.1; unfold horizon; positivity⟩
  rw [entrySlow,entrySlow,hc.at_prefix g.order g.entry he.1 hw hm ht,← WithLp.sub_snd,
    ← sub_sub]
  exact (hc.slow_tail g he hE hs hw hi hm hk hkm).trans
    (mul_le_mul_of_nonneg_left (norm_high_le _ _ _) (mul_nonneg
      (g.tailPrice_nn he.1.le hE) (by positivity)))

end FoldManifolds

