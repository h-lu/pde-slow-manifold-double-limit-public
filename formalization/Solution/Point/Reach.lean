module
public import Solution.Point.Input
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low labels give genuine solution arcs up to the same first exit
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

theorem Propagates.low_fixed (h : Propagates p n e m₀ (par 0 w₀)) (hw : w₀ ∈ ballN n p.r)
    (hl : low p e w₀ = w₀) (ht : t ∈ Icc 0 (horizon p e)) :
    m₀.lab (par 0 w₀) t = w₀ := by
  obtain ⟨_,_,hi,hj⟩ := h.2.2.1 t ht
  have hh : high p e (m₀.lab (par 0 w₀) t) = 0 := by
    apply eq_of_coords
    intro j
    change _ = (0:ℝ)
    by_cases hc : J p e ≤ j ∧ keeps n j
    · have he := (hj j hc.1 hc.2).2.1
      have h₀ : high p e w₀ j = 0 := by rw [high,hl,sub_self,ext_zero]; rfl
      rw [par_snd,h₀,abs_zero,mul_zero] at he
      exact abs_nonpos_iff.mp he
    exact high_inactive (h.label_mem hw ht) hc
  rw [par_snd,hl] at hi
  rw [high,hi] at hh
  exact sub_eq_zero.mp (extLI.injective (hh.trans ext_zero.symm))

namespace LocalPassage
variable (h : LocalPassage p n e c m₀)
include h

theorem time (hw : w₀ ∈ ballN n p.r) : m₀.τ w₀ ∈ Ioo 0 (horizon p e) :=
  ⟨(h.2.2.2.1 _ hw).2.2.1,(h.2.2.2.1 _ hw).2.2.2.1⟩

theorem start_value (hw : w₀ ∈ ballN n p.r) :
    entranceOrbit m₀ w₀ 0 = m₀.ψ (par 0 w₀) :=
  (h.2.2.2.2 _ (h.entrance_mem hw)).2.2.1.orbit_start

theorem at_low (hw : w₀ ∈ ballN n p.r) (hl : low p e w₀ = w₀) :
    EqOn (entranceOrbit m₀ w₀) (fixedPath m₀ w₀) (Icc 0 (horizon p e)) ∧
    m₀.stop (par 0 w₀) = m₀.τ w₀ := by
  obtain ⟨_,_,hy,_,hf,_⟩ := h.2.2.2.2 _ (h.entrance_mem hw)
  have hv : EqOn (entranceOrbit m₀ w₀) (fixedPath m₀ w₀) (Icc 0 (horizon p e)) := by
    intro t ht
    simp only [entranceOrbit,orbit,Function.comp_apply,coord,hy.low_fixed hw hl ht,fixedPath]
  refine ⟨hv,hf.2.unique ((h.2.2.2.1 w₀ hw).2.2.2.2.2.1.congr_on ?_)⟩
  intro t ht
  exact congrArg aMean (hv (Icc_subset_Icc_right (h.time hw).2.le ht))

theorem low_reached (hw : w₀ ∈ ballN n p.r) (hl : low p e w₀ = w₀)
    (ht : t ∈ Icc 0 (m₀.τ w₀)) : fixedPath m₀ w₀ t ∈ reached p n m₀ := by
  obtain ⟨hv,he⟩ := h.at_low hw hl
  have hd := h.time hw
  let u : unitInterval := ⟨t/m₀.τ w₀,div_nonneg ht.1 hd.1.le,(div_le_one hd.1).mpr ht.2⟩
  have hh : gamma m₀ w₀ u = fixedPath m₀ w₀ t := by
    change entranceOrbit m₀ w₀ (t/m₀.τ w₀*m₀.stop (par 0 w₀)) = _
    rw [he,div_mul_cancel₀ _ hd.1.ne']
    exact hv (Icc_subset_Icc_right hd.2.le ht)
  exact hh ▸ (unionArcs_mem (f := gamma m₀) hw u)

theorem low_manifold (hn : 0 < n) (hj : n ≤ J p e) :
    manifold p n m₀ = reached p n m₀ := by
  refine Subset.antisymm ?_ h.2.2.1
  rintro _ ⟨x,hx,rfl⟩
  have hi : low p e x.snd = x.snd := by
    unfold low
    rw [← hx.1.1,clip_comm,clip_nest hn hj]
  exact h.low_reached hx.1 hi hx.2

end LocalPassage


end FoldManifolds
