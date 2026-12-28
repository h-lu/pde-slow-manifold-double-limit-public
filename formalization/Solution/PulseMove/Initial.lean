module
public import Solution.PulseMove.Pulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Initial slow coordinate and the relative estimate for variations with a low input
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

def lowPulse (p : Data) (n : ℕ) (e : ℝ) (A : ℝ → ℝ) (κ : Critical) (u v : W) : Path :=
  fun t => rootCol p n e A κ t u v

namespace AtRoot
variable (h : AtRoot p l n K b C M δ N e H A κ g)
include h

variable (hu : u ∈ ballN n (2*p.r)) (hl : low p e u = u)
    (hv : clip n v₀ = v₀) (hv' : low p e v₀ = v₀)
include hu hv

theorem initial :
    (lowPulse p n e A κ u v₀ (past p e)).snd = ext v₀ := by
  change (freeColumn p n e (past p e) (A (past p e)) κ u v₀ (past p e)).snd = _
  rw [RootStability.free_start h.data.force h.data.launch h.entrance _ hu.2,
    pairLift_derivative h.entrance hu.2,pt_snd,hv]

include hl hv'

theorem motion : ∃ F,
    ColumnMotion p e (forceLip p l b C) (lowPulse p n e A κ u v₀) F := by
  have hd := h.data.launch
  have h₀ := h.data.force
  have hz := h.initial hu hv
  have hc := hd.columns h₀ h.entrance (A (past p e)) hu.2 v₀
  refine ⟨_,hd.small.1,h₀.lip_nonneg,hc,fun t ht => h₀.lipschitz_field hd.small ht n _ _,?_,?_⟩
  · intro t ht s hs
    have ha := h.seed.damped_column h.entrance h₀.toCutDomain h.data.root.toRootDomain
      hd.small h.gate h.smooth hu.2 ht hs v₀
    have hy : activeLow p n e v₀ = v₀ := by rw [activeLow_apply,hv,hv']
    rw [h.label hs hu.2 hy,h.label ht hu.2 hy,activeLow_eq hu hl] at ha
    exact ha
  rw [hz,← ext_clip,show clip (J p e) v₀ = v₀ from hv']

theorem inverse (ht : t ∈ stepInterval p e) :
    ‖v₀‖ ≤ Real.exp (rootRate p e (forceLip p l b C)*(t-past p e))*
      ‖rootCol p n e A κ t u v₀‖ := by
  obtain ⟨F,hf⟩ := h.motion hu hl hv hv'
  have hi := hf.from_hit ht (left_mem_Icc.mpr hf.dyn.1)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hi
  have hh := (WithLp.norm_snd_le _ _).trans hi
  rwa [h.initial hu hv,norm_ext] at hh

end AtRoot

end FoldManifolds

