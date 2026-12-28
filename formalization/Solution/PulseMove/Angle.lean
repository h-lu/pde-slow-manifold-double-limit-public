module
public import Solution.PulseMove.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The transverse high axes and the low variations admit a uniform splitting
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

theorem high_cross (m : ℕ) (v : E) (w : W) (hw : clip m w = 0)
    (hv : ‖v.snd-P m v.snd‖ ≤ ‖v‖/4) :
    ‖v‖ + ‖w‖ ≤ 5*‖v + slowAxis w‖ := by
  have hi := (tail_contraction m (v+slowAxis w).snd).trans (WithLp.norm_snd_le _ _)
  change ‖v.snd + ext w - P m (v.snd + ext w)‖ ≤ _ at hi
  rw [P_add,← ext_clip,hw,ext_zero,add_zero,add_sub_right_comm,add_comm] at hi
  have h₀ := (norm_le_norm_sub_add (ext w) (ext w+(v.snd-P m v.snd)))
  rw [sub_add_cancel_left,norm_neg,norm_ext] at h₀
  have h₁ := norm_le_norm_sub_add v (v + slowAxis w)
  rw [sub_add_cancel_left,norm_neg,slowAxis_norm] at h₁
  linarith [norm_nonneg (v + slowAxis w)]

namespace AtRoot
variable (h : AtRoot p l n K b C M δ N e H A κ g)
include h

theorem angle (hu : u ∈ ballN n (2*p.r)) (hl : low p e u = u)
    (ht : t ∈ stepInterval p e) (hn : Subrank (J p e) n)
    (hh : 1+4*forceLip p l b C ≤ slowRate p e (J p e)-rootRate p e (forceLip p l b C))
    (v : W) :
    ‖rootCol p n e A κ t u (low p e v)‖ + ‖v - low p e v‖ ≤
      5*‖rootCol p n e A κ t u (low p e v) + slowAxis (v - low p e v)‖ := by
  have h₀ : clip n (low p e v) = low p e v := by
    apply eq_of_coords
    intro j
    rw [low,clip_apply,clip_apply]
    split
    · rfl
    next hj => rw [ite_eq_right (fun h' => hj (hn _ h'))]
  obtain ⟨F,hF⟩ := h.motion hu hl h₀ (low_idem p e v)
  apply high_cross (J p e) _ _ _ (hF.tail ht hh)
  rw [clip_sub,low,clip_idem,sub_self]

end AtRoot

end FoldManifolds
