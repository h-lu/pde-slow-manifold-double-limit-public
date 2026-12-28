module
public import Solution.SlowTail.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Restriction of the prescription at fixed time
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

theorem clip_further (hw : w ∈ ballN n a) (m : ℕ) : clip m w ∈ ballN n a :=
  ⟨by rw [clip_comm,hw.1],(norm_clip_le m w).trans_lt hw.2⟩

theorem low_further (hm : J p e ≤ m) (w : W) :
    low p e (clip m w) = low p e w := by
  rw [low,clip_comm]
  exact clip_nested (J_pos p e) hm (clip_idem _ _)

theorem Prescription.clipped (h : Prescription p n e f (par t w))
    (h' : Prescription p n e f (par t (clip m w))) (hm : J p e ≤ m)
    (hr : r ≤ m) :
    EqOn (prefixPath p e f (par t w) r) (prefixPath p e f (par t (clip m w)) r)
      (stepInterval p e) := by
  change EqOn (partialPath _ _ _) (partialPath _ _ _) _
  induction r with
  | zero =>
    rw [partialPath_zero,partialPath_zero,par_snd,par_snd,low_further hm]
    exact fun _ _ => rfl
  | succ r ih =>
    have hu := ih (Nat.le_of_succ_le hr)
    rw [partialPath_succ,partialPath_succ]
    have hx := h.increments r
    have hy := h'.increments r
    by_cases hj : J p e ≤ r ∧ keeps n r
    · rw [ite_eq_left hj] at hx hy
      have he := hx.1.change_path hu
      have hw : high p e w r = high p e (clip m w) r := by
        rw [high_active hj.1,high_active hj.1,ext_clip,P_apply,
          ite_eq_left (show keeps m r from Or.inr hr)]
      rw [par_snd,hw] at he
      intro s hs
      exact congrArg₂ (· + ·) (hu hs) (hy.2.1 _ he hs)
    · rw [ite_eq_right hj] at hx hy
      rwa [hx,hy,add_zero,add_zero]

end FoldManifolds

