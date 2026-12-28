module
public import Solution.WeakInput.Entry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A projected inverse and the price of changing the upper labels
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

structure WeakChart (p : Data) (n : ℕ) (e E₀ i : ℝ) (f : Frame) : Prop where
  inverse : ∀ m : ℕ, ∀ v ∈ ballN n (2*p.r), clip m v = v →
    ∀ w ∈ ballN n (2*p.r), clip m w = w →
    ‖lower p i (ext (v-w))‖ ≤ 2*slowDist p i m (entrySlow f v) (entrySlow f w)
  change : ∀ m ≥ J p e, ∀ v ∈ ballN n (2*p.r), ∀ w ∈ ballN n (2*p.r),
    slowDist p i m (entrySlow f (clip m v)-entrySlow f (clip m w))
      (entrySlow f v-entrySlow f w) ≤ E₀*logLoss p m*‖lower p i (ext (v-w))‖


theorem Construction.weak_chart (hc : Construction p n e A k f) (g : CutDomain p l K b C)
    (h : RootDomain p δ) (hg : EntranceData p n k) (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1)
    (h₀ : firstLoss p l b C * (J p e:ℝ)⁻¹ ≤ 1/4)
    (ht : TailBounds p n e E₀ f) (hE : E₀*logLoss p (J p e) ≤ 1/4)
    (hi : i ∈ Icc (-p.h) p.h) : WeakChart p n e E₀ i f := by
  constructor
  · intro m v hv hv' w hw hw'
    exact slowDist_inverse hi.2 hv' hw' (hc.entry_weak g h hg he he' h₀ ht hE hv hw hi)
  intro m hm v hv w hw
  let x := fun v => remainder p n e f m (par 0 v)
  have hs := ht.label (t := 0)
    ⟨le_rfl,by have := g.entry; have := he.1; unfold horizon; positivity⟩ hw hv hi hm
  have hz (z) : P m (lower p i (ext (z-clip m z))) = 0 := by
    rw [← lower_P _ hi.2,← ext_clip,clip_sub,clip_idem,sub_self,ext_zero,lower_zero _ hi.2]
  rw [slowDist_comm hi.2,slowDist,sub_sub_sub_comm,hc.slow_difference g he.1 hv hm,
    hc.slow_difference g he.1 hw hm,add_sub_add_comm,lower_add _ hi.2,P_add,lower_sub _ hi.2,
    P_sub,hz,hz,sub_zero,zero_add]
  exact (norm_P_le _ _).trans ((WithLp.norm_snd_le _ (obs p i (x v-x w))).trans hs)

end FoldManifolds

