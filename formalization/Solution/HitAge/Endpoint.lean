module
public import Solution.HitSlip.Time
public import Solution.Height.Foot
public import Solution.Inlet.Family
public import Solution.Threshold.Ages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of slow times from the endpoints of paired arcs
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

variable {d₀ : ℕ} {V₁ : ℝ → ℝ} {i : Test} {E₁ E₂ : ℝ} {w₂ : W}

variable {D : Bounds}

theorem ArcPairing.last {f g : Arc} (h : ArcPairing A f g) : ‖f 1-g 1‖ ≤ A := by
  obtain ⟨π,hπ,hd⟩ := h
  have hv : π 1 = 1 := by
    obtain ⟨x,hx⟩ := π.surjective 1
    exact le_antisymm (show _ ≤ (⊤ : unitInterval) from le_top)
      (hx.symm.trans_le (hπ.monotone (show x ≤ (⊤ : unitInterval) from le_top)))
  simpa only [hv] using hd 1

theorem Reduced.final_mean (h : Reduced p n D k₀ w₀) (hb : 0 < p.b) :
    bMean (singularArc p k₀ w₀ 1) = p.b-k₀.T w₀ := by
  have ht := right_mem_Icc.mpr ((half_pos hb).trans h.1).le
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hs,_⟩ := h
  rw [singularArc,ite_eq_right (show ¬ (1:unitInterval).val ≤ 1/2 by
    change ¬ (1:ℝ) ≤ 1/2
    norm_num)]
  exact (hs _ ht).2.2.1

theorem LocalPassage.final_mean (h : LocalPassage p n e c m₀) (hw : w₀ ∈ ballN n p.r) :
    bMean (gamma m₀ w₀ 1) = p.b-e*m₀.stop (par 0 w₀) := by
  obtain ⟨_,_,hy,ht,hf,_⟩ := h.2.2.2.2 _ (h.entrance_mem hw)
  have hi : Extended p n e 0 (horizon p e) (orbit m₀ (par 0 w₀)-meanPath p e) :=
    hy.2.2.2
  change bMean (orbit m₀ (par 0 w₀) (1*m₀.stop (par 0 w₀))) = _
  rw [one_mul]
  exact hi.full_clock ⟨hf.2.1,ht.le⟩

theorem ArcPairing.duration (h : ArcPairing A (gamma m₀ w₀) (singularArc p k₀ w₀))
    (hl : LocalPassage p n e c m₀) (hw : w₀ ∈ ballN n p.r)
    (hr : Reduced p n D k₀ w₀) (hb : 0 < p.b) :
    |e*m₀.stop (par 0 w₀)-k₀.T w₀| ≤ A := by
  have hi := observed_slow (p := p) le_rfl (gamma m₀ w₀ 1) (singularArc p k₀ w₀ 1)
  rw [obs_self,hl.final_mean hw,hr.final_mean hb,sub_sub_sub_cancel_left,abs_sub_comm] at hi
  exact hi.trans h.last

end FoldManifolds

