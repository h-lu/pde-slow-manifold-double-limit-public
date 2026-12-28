module
public import Solution.LiftBounds.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The comparison applies at the actual physical hit, including both end levels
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

def foot (p : Data) (S : Family) (e : ℝ) (n : ℕ) (w : W) :=
  low p e (entranceAt n (S.m e n) w)

def hitMoment (S : Family) (e : ℝ) (n : ℕ) (w : W) (α : ℝ) :=
  flightTime n (S.m e n) w α

def hitDerivative (S : Family) (e : ℝ) (n : ℕ) (w : W) (α : ℝ) :=
  columns n (hitFrame (S.m e n)) w α

theorem AtEntrance.foot (h : AtEntrance p n (S.m e n) w₀ (entranceAt n (S.m e n) w₀)) :
    ‖FoldManifolds.foot p S e n w₀‖ < p.r :=
  (norm_clip_le _ _).trans_lt h.mem.2

theorem HeatFamily.physical (h : HeatFamily p l K b C M δ N e H S) (hp : PassageFamily p K S)
    (he : e ∈ Ioc 0 S.ε₀) (hn : Subrank (J p e) n)
    (hw : ‖w₀‖ ≤ p.r/4) (ha : α ∈ Icc 0 p.ρ)
    (ht : 1 ≤ hitMoment S e n w₀ α) :
    hitMoment S e n w₀ α ∈ Ico 1 (last p e) ∧
    Split (hitDerivative S e n w₀ α) ∧ ∃ P,
      HeatBasis p n e (Real.exp (S.C₀/e)) (S.A e) (S.crit n) (hitMoment S e n w₀ α)
        (foot p S e n w₀) P ∧ Beside (20*e^9) (hitDerivative S e n w₀ α) P := by
  obtain ⟨_,_,_,_,hg⟩ := hp.local_graph
  have hd := (h.data n).data
  obtain ⟨v,hv,hc⟩ := (hp.physical_hits hd.root.radius e he n).observed
    (hg _ he n).1 (hg _ he n).2 hd.root.radius hw ha
  have hx : par (hitMoment S e n w₀ α) v ∈ strip (horizon p e) (2*p.r) :=
    ⟨Ioo_subset_Icc_self hv.time,hv.point.2⟩
  have hj := jetDomain_mem hd.force.order hd.force.entry hd.launch.small.1 hx
  obtain ⟨hi,hb⟩ := h.control n hn _ _ hx ht hc
  refine ⟨⟨ht,hj.1.1.2⟩,hv.split,
    mainColumn p n e (S.m e n) (par (hitMoment S e n w₀ α) v),?_,?_⟩
  · rw [hv.low] at hi
    exact hi
  · unfold hitDerivative
    rw [hv.column]
    exact hb

end FoldManifolds
