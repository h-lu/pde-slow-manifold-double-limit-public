module
public import Solution.LiftBounds.Damped
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform recovery on the stopped charts with the original exponent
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

structure HeatFamily (p : Data) (l : ℕ) (K b C M δ N e H : ℝ) (S : Family) : Prop where
  data : ∀ n, AtRoot p l n K b C M δ N e H (S.A e) (S.crit n) (S.m e n)
  control : ∀ n, Subrank (J p e) n → ∀ (t : ℝ) (v : W),
    par t v ∈ strip (horizon p e) (2*p.r) → 1 ≤ t → Cooled p n e (par t v) →
    let P := mainColumn p n e (S.m e n) (par t v)
    HeatBasis p n e (Real.exp (S.C₀/e)) (S.A e) (S.crit n) t (low p e v) P ∧
    Beside (20*e^9) (fderiv ℝ (lift n (S.m e n).ψ) (par t v)) P

theorem FixedSelection.heat {q : PreparedModel p} (h : FixedSelection q R₀ S) (hB : 1 ≤ p.B) :
    ∃ δ N, RootStability {p with r := R₀} δ N ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ H,
      HeatFamily {p with r := R₀} q.l q.K q.b q.C q.M δ N e H S := by
  have hi := h.inside
  obtain ⟨W,a,T,c,D,S',g,hq,rfl⟩ := h.charts
  obtain ⟨δ,N,hd⟩ := hq.stability
  refine ⟨δ,N,hd,?_⟩
  filter_upwards [hq.budget hB,Ioc_mem_nhdsGT hq.small.1] with e hb he
  obtain ⟨R,hR⟩ := hb
  have hp := (past_bounds p q.domain.order e).2.le
  have hs := (hq.start e he).2.1.2.2.2.2.1
  have hd' := hi _ he _ (left_mem_Icc.mpr (hp.trans hs.le))
  have h₀ (n) := hq.recovery he n
  have hh (n) : AtRoot {p with r := R₀} q.l n q.K q.b q.C q.M δ N e R
      (S'.A e) (S'.crit n) (S'.m e n) :=
    ⟨⟨hq.force,hd,⟨(h₀ n).chain.parameter,
      (h₀ n).chain.initial.parameter.2.trans (by norm_num),le_rfl,hp⟩,hd'⟩,
      hR.cut,(h₀ n).seed,(h₀ n).base.smooth,hq.entrances n⟩
  refine ⟨R,fun n => ?_,fun n hn t v hx ht hc => ?_⟩
  · exact ⟨(hh n).data,hR.cut,(hh n).seed,(hh n).smooth,(hh n).entrance⟩
  exact (h₀ n).restored (hh n) hR hn hx ht hc

theorem HeatFamily.narrow (h : HeatFamily p l K b C M δ N e H S) (r : ℝ) :
    HeatFamily p l K b C M δ N e H (S.narrow r) := ⟨h.data,h.control⟩

end FoldManifolds

