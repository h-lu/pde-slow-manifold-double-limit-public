module
public import Solution.Inlet.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entry jets supply the uniform initial condition for singular comparison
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

theorem EntryGraph.start_distance (h : EntryGraph p n e C k₀ m₀)
    (hw : w₀ ∈ ballN n p.r) (hb : bMean (m₀.ψ (par 0 w₀)) = p.b)
    (he : k₀.red w₀ 0 = atBase p w₀) :
    ‖m₀.ψ (par 0 w₀)-incoming k₀ w₀ 0‖ ≤ C*e := by
  have hi := (h.2.2.2.2.1 w₀ hw).2.1
  let x := m₀.ψ (par 0 w₀)
  have hs : ‖x.snd-atBase p w₀‖ = ‖zEntry m₀ w₀-w₀‖ := by
    have hh : x.snd = vOf p.b (zEntry m₀ w₀) := by
      rw [← hb]; exact (vOf_decompose _).symm
    rw [hh,atBase,vOf,vOf,add_sub_add_left_eq_sub,← extLI_apply,← extLI_apply,← map_sub]
    exact extLI.norm_map _
  refine (pair_norm_le _).trans ?_
  rw [fast_sub,slow_sub,incoming,pt_fst,pt_snd,he,hs]
  unfold jet at hi
  refine le_trans ?_ hi
  rw [add_comm]
  exact add_le_add (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))

namespace ComparisonPlan
variable (j₁ : ComparisonPlan j₀)
include j₁

theorem start {T : ℝ} (h : Flight z j₀.a j₀.r j₀.D₀ j₀.width e n Y t u)
    (hg : RegularBranch q n j₀.a j₁.R w₀ T Z)
    (hl : ∀ s ∈ Icc 0 T, ‖labelPath Z s‖ < j₀.D₀)
    (hC : 0 < C) (hx : ‖Y 0-Z 0‖ ≤ C*e) (he : SweepTime q j₀.a j₁.c e) :
    CoupledRun z j₀.a j₀.r j₀.D₀ j₀.width j₁.R j₁.c (j₁.price C) e n w₀ Y Z t u T := by
  refine ⟨h,hg,j₁.lag,j₁.sweep,he,j₁.price_pos hC,?_⟩
  have ht : 8*j₀.a/e ∈ Icc 0 u :=
    ⟨div_nonneg (by linarith [j₀.age]) h.rate.le,h.left.le.trans h.exit.2.le⟩
  have h₀ := mul_div_cancel₀ (8*j₀.a) h.rate.ne'
  have hT := h₀.trans_le hg.last.le
  have hh := h.early_reduced hg.toReducedMotion q.domain q.block.tests.sections
    j₁.local_gain j₁.modulus h.small_e ht hT (hT.trans hg.times.2.le)
    (fun _ hs => (h.first_band _ hs).trans j₁.small.2) (fun s hs => by
      have hi := Icc_subset_Icc_right hT hs
      exact (hg.root_distance hi).trans ((mul_le_mul_of_nonneg_left
        (add_le_add (hs.2.trans (h₀.trans_le h.early_age)) (hl _ hi).le)
        (by linarith [q.branch.launchSlope_pos,q.graph_nn])).trans j₁.near)) hC.le
    (hx.trans (mul_le_mul_of_nonneg_left h.linear_delay hC.le))
  intro s hs
  rw [price,mul_assoc]
  exact hh _ hs

theorem pair (ht : j₁.tube R₀) (hw : w₀ ∈ ballN n R₀) (hC : 0 < C)
    (h : j₀.Chart R₀ e n m₀) (hp : LocalPassage (chosen p B₀ R₀) n e c m₀)
    (hg : EntryGraph (chosen p B₀ R₀) n e C (q.κ n) m₀)
    (he : SweepTime q j₀.a j₁.c e) (hs : j₁.price C * delay p e ≤ z.c*j₀.a) :
    ArcPairing (z.arcPrice (j₁.price C) j₁.c * delay p e) (gamma m₀ w₀)
      (singularArc p (q.κ n) w₀) := by
  obtain ⟨u,hf⟩ := h.arcs w₀ hw
  obtain ⟨hr,hl⟩ := ht _ _ hw
  have hv := hf.clock _ (left_mem_Icc.mpr (hf.positive_start.le.trans hf.in_range))
  rw [hp.start_value hw,clock,mul_zero,sub_zero] at hv
  have hi := hg.start_distance hw hv hr.reduced.2.2.1
  rw [← hp.start_value hw] at hi
  exact (j₁.start hf hr hl hC hi he).pairing hs

end ComparisonPlan

end FoldManifolds

