module
public import Solution.Observed.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Damping at the true hit, before and at the exit
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}
variable {ι : Type} {f₁ : Filter ι} {ν : ι → ℕ} {ε₁ X₁ X₂ X₃ : ι → ℝ}
  {U : ℝ} {P Q : Col} {α₀ : ℝ}
variable {S : Family} {E₀ T₀ : ℝ} {d₁ : D}
variable {c₀ : ℕ → ℝ}
variable {q : PreparedModel p} {z₀ : Corridor q} {j₀ : PathBounds z₀} {B₀ R₀ : ℝ}

structure ObservedLevel (p : Data) (S : Family) (e α a r L u : ℝ) : Prop where
  reference : u ∈ Ioc 0 (S.endA e)
  age : a ≤ e*u
  sample : ∀ n, ∀ w : W, ‖w‖ ≤ r → ∃ v t,
    SampleAt p n e (S.m e n) w v t (columns n ((hitFamily S).m e n) w α) ∧
    Cooled p n e (par t v) ∧ 1 ≤ t ∧ e*|t-u| ≤ L*‖w‖

theorem Physical.observed (hp : Physical p n (hitFrame f)) (h : LocalPassage p n e c f)
    (hg : EntryGraph p n e C k f) (hr : 0 < p.r) (hw : ‖w‖ ≤ p.r/4)
    (ha : α ∈ Icc 0 p.ρ) :
    ∃ v, SampleAt p n e f w v (flightTime n f w α) (columns n (hitFrame f) w α) ∧
      Cooled p n e (par (flightTime n f w α) v) := by
  let x := entryCoord n f w
  let t := flightTime n f w α
  let v := f.lab x t
  obtain ⟨hx,_,_,ht,ht',_,hy,hs,_⟩ := hp w hw α ha
  have hx' : x ∈ domain p n f.τ := h.entrance_mem hx
  have hs' := h.2.2.2.2 x hx'
  have hT : f.stop x < horizon p e := hs'.2.2.2.1
  have hy' : v ∈ ballN n p.r := hy.1
  have hz := hs'.2.2.1.2.2.1 t (show t ∈ Icc x.fst (horizon p e) from
    ⟨ht.le,(le_trans ht' hT.le)⟩)
  refine ⟨v,⟨⟨ht,lt_of_le_of_lt ht' hT⟩,⟨hy'.1,by linarith [hy'.2]⟩,?_,hz.2.2.1,rfl,hs⟩,⟨hy'.1,by change ‖v‖ < 2*p.r; linarith [hy'.2]⟩,x.snd,
    ⟨hx.1,by linarith [show ‖x.snd‖ < p.r from hx.2]⟩,?_⟩
  · exact hz.2.1.trans (hg.inverse_size hw hr)
  intro j hj hk
  have hh := (hz.2.2.2 j hj hk).2.1
  change |high p e v j| ≤ Real.exp (-(e*μ p j*(t-0))/2)*|high p e x.snd j| at hh
  rw [sub_zero] at hh
  exact hh


end FoldManifolds
