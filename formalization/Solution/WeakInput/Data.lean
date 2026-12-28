module
public import Solution.WeakInput.Difference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projected physical entrance data common to two ranks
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
variable {v₂ : W} {K₀ : ℝ} {k' : Critical}

def entranceAt (n : ℕ) (f : Frame) (w : W) := f.inverse (clip n w)

structure AtEntrance (p : Data) (n : ℕ) (f : Frame) (w v : W) : Prop where
  mem : v ∈ ballN n p.r
  slow : entrySlow f v = atBase p (clip n w)

theorem Physical.at_entrance (hp : Physical p n (hitFrame f)) (hρ : 0 < p.ρ)
    (hw : ‖w‖ ≤ p.r/4) : AtEntrance p n f w (entranceAt n f w) := by
  have h := hp _ hw 0 ⟨le_rfl,hρ.le⟩
  exact ⟨h.1,congrArg WithLp.snd h.2.2.1⟩

theorem AtEntrance.wide (h : AtEntrance p n f w v) (hr : 0 < p.r) :
    v ∈ ballN n (2*p.r) :=
  ⟨h.mem.1,by linarith [h.mem.2]⟩

theorem AtEntrance.common (h : AtEntrance p n f w v₀) (h' : AtEntrance p pde f' w v₁)
    (hi : i ≤ p.h) (hm : 0 < m) (hmn : m ≤ n) :
    slowDist p i m (entrySlow f v₀) (entrySlow f' v₁) = 0 := by
  rw [h.slow,h'.slow,clip_pde,atBase,atBase,vOf,vOf,slowDist,
    add_sub_add_left_eq_sub,← lower_P _ hi,P_sub,← ext_clip,← ext_clip,clip_nest hm hmn,sub_self,
    lower_zero _ hi,norm_zero]

def discardBound (p : Data) (l : ℕ) (b C e E₀ : ℝ) :=
  2*tailPrice p l b C e E₀*p.r + E₀

structure InputPair (p : Data) (l n : ℕ) (K b C e E₀ c i : ℝ)
    (S : Family) (w v₀ v₁ : W) : Prop where
  domain : CutDomain p l K b C
  radius : 0 < p.r
  ep : e ∈ Ioc 0 p.b
  cost : 0 ≤ E₀
  order : i ∈ Icc (-p.h) p.h
  initial : AtEntrance p n (S.m e n) w v₀
  limit : AtEntrance p pde (S.m e pde) w v₁
  laws : ∀ j, Construction p j e (S.A e) (S.crit j) (S.m e j) ∧ OneStep p j e E₀ c
  rank : PrefixComparison p S n e E₀
  chart : WeakChart p pde e E₀ i (S.m e pde)

end FoldManifolds
