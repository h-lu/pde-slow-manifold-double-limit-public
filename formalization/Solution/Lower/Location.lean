module
public import Solution.Lower.Input
public import Solution.Match.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The transported label at a prescribed physical hit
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


structure SampleAt (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (w v : W) (t : ℝ) (P : Col) : Prop where
  time : t ∈ Ioo 0 (horizon p e)
  point : v ∈ ballN n (2*p.r)
  size : ‖v‖ ≤ 4/3*‖w‖
  low : low p e v = low p e (f.inverse (clip n w))
  column : P = fderiv ℝ (lift n f.ψ) (par t v)
  split : Split P

theorem Physical.sample (hp : Physical p n (hitFrame f)) (h : LocalPassage p n e c f)
    (hg : EntryGraph p n e C k f) (hr : 0 < p.r) (hw : ‖w‖ ≤ p.r/4)
    (ha : α ∈ Icc 0 p.ρ) :
    ∃ v, SampleAt p n e f w v (flightTime n f w α) (columns n (hitFrame f) w α) := by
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
  refine ⟨v,⟨ht,lt_of_le_of_lt ht' hT⟩,⟨hy'.1,by linarith [hy'.2]⟩,?_,hz.2.2.1,rfl,hs⟩
  exact hz.2.1.trans (hg.inverse_size hw hr)

theorem SampleAt.low_error (h : SampleAt p pde e f w v t P)
    (hg : EntryGraph p pde e C k f) (hw : ‖w‖ < p.r/2) (hv : ‖w₀‖ < p.r)
    (hl : FoldManifolds.low p e w₀ = w₀) :
    ‖activeLow p pde e v-w₀‖ ≤ 4/3*‖w-zEntry f w₀‖ := by
  rw [activeLow_apply,clip_pde,h.low,clip_pde]
  have hi := hg.inverse_compare (v := w₀) ⟨clip_pde w,hw⟩ ⟨clip_pde _,hv⟩
  have hh := (norm_clip_le (J p e) (f.inverse w-w₀)).trans hi
  rwa [clip_sub,show clip (J p e) w₀ = w₀ from hl] at hh

end FoldManifolds
