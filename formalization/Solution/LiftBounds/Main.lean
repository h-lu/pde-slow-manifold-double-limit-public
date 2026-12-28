module
public import Solution.LiftBounds.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The missing axes in the leading differential
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

def mainColumn (p : Data) (n : ℕ) (e : ℝ) (g : Frame) (x : D) : Col :=
  baseColumn p n e g x + slowAxis ∘L (labelCL - activeLow p n e ∘L labelCL)

theorem mainColumn_apply (p : Data) (n : ℕ) (e : ℝ) (g : Frame) (x y : D) :
    mainColumn p n e g x y = baseColumn p n e g x y + slowAxis (y.snd-activeLow p n e y.snd) := rfl

theorem mainColumn_time (p : Data) (n : ℕ) (e : ℝ) (g : Frame) (x : D) :
    mainColumn p n e g x (par 1 0) = baseColumn p n e g x (par 1 0) := by
  rw [mainColumn_apply,par_snd,map_zero,sub_zero,map_zero,add_zero]

theorem Subrank.active (hn : Subrank (J p e) n) (v : W) :
    activeLow p n e v = low p e v := by
  rw [activeLow_apply,low,clip_comm]
  apply extLI.injective
  simp only [extLI_apply,ext_clip]
  exact hn.retained (show P (J p e) (P (J p e) (ext v)) = _ from P_idem _ _)

theorem AtRoot.main_label (h : AtRoot p l n K b C M δ N e H A κ g)
    (hx : par t v₀ ∈ jetDomain p e) (hn : Subrank (J p e) n) (v : W) :
    mainColumn p n e g (par t v₀) (par 0 v) =
      rootCol p n e A κ t (low p e v₀) (low p e v) + slowAxis (v-low p e v) := by
  have hi := baseColumn_project h.smooth hx (par 0 v)
  rw [par_fst,par_snd] at hi
  rw [mainColumn_apply,par_snd,← hi,h.direction (w₀ := v₀) (t := t) (wide_step hx.1) hx.1.2
    (activeLow_twice p n e v),hn.active,hn.active]
  rfl

theorem AtRoot.basis (h : AtRoot p l n K b C M δ N e H A κ g)
    (hx : par t v₀ ∈ jetDomain p e) (hn : Subrank (J p e) n)
    (ht : t ∈ Ioo (past p e) (last p e)) (hE : 1 ≤ E₀)
    (hh : 1+4*forceLip p l b C ≤ slowRate p e (J p e)-rootRate p e (forceLip p l b C))
    (hm : ∀ v : D, bMeanCL (fderiv ℝ (starterMap p n e g) (par t v₀) v) = 0)
    (hv : ‖baseColumn p n e g (par t v₀) (par 1 0)‖ ≤ E₀+1) :
    HeatBasis p n e E₀ A κ t (low p e v₀) (mainColumn p n e g (par t v₀)) := by
  have hd := h.data.launch.small.1
  refine ⟨⟨hd,h.data.launch.one⟩,hE,?_,by rw [mainColumn_time]; exact hv,
    ?_,h.main_label hx hn,?_⟩
  · intro v
    have he : bMeanCL (mainColumn p n e g (par t v₀) v) = v.fst*(-e) := by
      rw [mainColumn_apply,baseColumn_apply,map_add,map_add,hm,map_smul,zero_add,smul_eq_mul]
      change _ * flat (-e) 0 + ext _ 0 = _
      simp
    have hi := (coord_le (mainColumn p n e g (par t v₀) v).snd 0).trans (WithLp.norm_snd_le _ _)
    change |bMeanCL (mainColumn p n e g (par t v₀) v)| ≤ _ at hi
    rwa [he,abs_mul,abs_neg,abs_of_pos hd,mul_comm] at hi
  · rw [mainColumn_time,h.velocity (w₀ := v₀) ht hx.1.2,hn.active]; rfl
  intro v
  rw [h.main_label hx hn]
  have ha := activeLow_mem n e (show ‖v₀‖ < 2*p.r from hx.1.2)
  rw [hn.active] at ha
  exact h.angle ha.1 ha.2 (Ioo_subset_Icc_self ht) hn hh v

end FoldManifolds
