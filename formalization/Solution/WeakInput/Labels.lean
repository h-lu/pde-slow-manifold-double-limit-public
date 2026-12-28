module
public import Solution.WeakInput.Short
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating a common low block in the slow entrance map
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

theorem Construction.slow_difference (hc : Construction p n e A k f) (g : CutDomain p l K b C)
    (he : 0 < e) (hw : w ∈ ballN n (2*p.r)) (hm : J p e ≤ m) :
    entrySlow f w - entrySlow f (clip m w) =
      ext (w-clip m w) + (remainder p n e f m (par 0 w)).snd := by
  have ht : (0:ℝ) ∈ Icc 0 (horizon p e) :=
    ⟨le_rfl,by have := g.entry; unfold horizon; positivity⟩
  have hh : high p e w - P m (high p e w) = ext (w-clip m w) := by
    rw [high,← ext_clip,clip_sub,show clip m (low p e w) = low p e w from
      clip_nested (J_pos _ _) hm (low_idem _ _ _),
      ← extLI_apply,← extLI_apply,← map_sub,sub_sub_sub_cancel_right,extLI_apply]
  rw [entrySlow,entrySlow,hc.at_prefix g.order g.entry he hw hm ht]
  simp only [remainder,base,par_fst,par_snd,hw.1,hh,WithLp.sub_snd,WithLp.add_snd,
    meanPath,pt_snd]
  abel

theorem Construction.start_slow (hc : Construction p n e A k f) (g : CutDomain p l K b C)
    (he : 0 < e) (hw : w ∈ ballN n (2*p.r)) :
    entrySlow f (low p e w) = flat p.b + (f.start (low p e w) 0).snd := by
  have ht : (0:ℝ) ∈ Icc 0 (horizon p e) :=
    ⟨le_rfl,by have := g.entry; unfold horizon; positivity⟩
  have hy := hc.2 (par 0 w) ⟨ht,hw⟩
  have hz : ∑ j ∈ Finset.range (J p e), f.inc (par 0 w) j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hi := hy.increments j
    rwa [ite_eq_right (fun h => (Finset.mem_range.mp hj).not_ge h.1)] at hi
  rw [entrySlow,low,hc.at_prefix g.order g.entry he hw le_rfl ht,prefixPath,hz,add_zero]
  simp [meanPath,clock,low]

end FoldManifolds
