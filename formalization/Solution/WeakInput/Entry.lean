module
public import Solution.WeakInput.Project
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering label differences under a projection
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

theorem Construction.entry_weak (hc : Construction p n e A k f) (g : CutDomain p l K b C)
    (h : RootDomain p δ) (hg : EntranceData p n k) (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1)
    (h₀ : firstLoss p l b C * (J p e:ℝ)⁻¹ ≤ 1/4)
    (ht : TailBounds p n e E₀ f) (hE : E₀*logLoss p (J p e) ≤ 1/4)
    (hv : v ∈ ballN n (2*p.r)) (hw : w ∈ ballN n (2*p.r)) (hi : i ∈ Icc (-p.h) p.h) :
    ‖lower p i (entrySlow f v-entrySlow f w - ext (v-w))‖ ≤
      1/2 * ‖lower p i (ext (v-w))‖ := by
  have h₁ := hc.slow_difference g he.1 hv le_rfl
  have h₂ := hc.slow_difference g he.1 hw le_rfl
  have hh := start_short g h hg hc.1 he he' h₀ (low_mem hv p e) (low_mem hw p e)
    (low_idem _ _ _) (low_idem _ _ _) hi
  have hl := lower_ext_clip hi.2 (J p e) (v-w)
  rw [clip_sub] at hl
  have ha := hh.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  have hs := ht.label (t := 0)
    ⟨le_rfl,by have := g.entry; have := he.1; unfold horizon; positivity⟩ hw hv hi le_rfl
  let x := fun v => remainder p n e f (J p e) (par 0 v)
  have h₃ : ‖lower p i (x v-x w).snd‖ ≤ (1/4)*‖lower p i (ext (v-w))‖ :=
    (WithLp.norm_snd_le _ (obs p i (x v-x w))).trans
      (hs.trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _)))
  have hid : entrySlow f v-entrySlow f w - ext (v-w) =
      ((f.start (low p e v) 0-f.start (low p e w) 0).snd - ext (low p e v-low p e w)) +
        (x v-x w).snd := by
    rw [sub_eq_iff_eq_add.mp h₁,sub_eq_iff_eq_add.mp h₂,
      show clip (J p e) v = low p e v from rfl,show clip (J p e) w = low p e w from rfl,
      hc.start_slow g he.1 hv,hc.start_slow g he.1 hw]
    simp only [x,low,WithLp.sub_snd,← extLI_apply,map_sub]
    abel
  rw [hid,lower_add _ hi.2]
  exact (norm_add_le _ _).trans ((add_le_add ha h₃).trans_eq (by ring))

end FoldManifolds
