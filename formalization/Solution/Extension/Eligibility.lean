module
public import Solution.Extension.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Testing the selected family at arbitrary positive elliptic tolerance
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {K A V L a v u t s e E₀ B C D r δ : ℝ}
  {b : ℝ → ℝ} {R : Reaction} {x y : BoxPoint} {w z : E} {f g : Scalar}
variable {Y Z G : Path} {τ σ c H η D₀ : ℝ} {m m' : Frame} {P₀ : ℝ → ℝ}
  {k : Critical} {d : Bounds} {S : Family} {w₀ w₁ : W} {x₀ : FoldManifolds.D}
variable {Y₀ : ℝ} {u₀ v₀ y₀ : X} {h₀ : FrozenPlan p K}

theorem Construction.trial (hm : Construction p n e P₀ k m)
    (hd : RootDomain p δ) (hk : EntranceData p n k) (hn : 0 < n)
    (hη : rootLip p * (2*p.r) ≤ η)
    (hs : ∀ w ∈ ballN n (2*p.r), low p e w = w → ∀ t ∈ stepInterval p e,
      ContDiffAt ℝ 1 (starterMap p n e m) (par t w))
    (ht : ∀ x ∈ cylinder n (horizon p e) (2*p.r), ∀ j ≥ J p e,
      ContDiffAt ℝ 1 (remainder p n e m j) x) :
    Trial p n e η P₀ m := by
  refine ⟨fun w hw hl => ?_,fun x hx => ?_⟩
  · obtain ⟨hy,hi⟩ := hm.1 _ hw hl
    dsimp only
    rw [hi,pt_snd,pt_fst,add_sub_cancel_right]
    exact ⟨hy,rfl,(hd.magnitude hk hw).trans_lt
      ((mul_lt_mul_of_pos_left hw.2 (one_pos.trans_le hd.lip)).trans_le hη),
      hk.elliptic w hw,hs w hw hl⟩
  · have hp := hm.2 x hx
    refine ⟨fun j => ?_,hp.finite hn hx,ht x hx⟩
    have hy := hp.1 j
    have hi : j ∈ Ico (J p e) n ↔ J p e ≤ j ∧ keeps n j := by
      simp [keeps,pde,hn.ne']
    simp only [hi]
    split at hy
    · next h => rw [ite_eq_left h]; exact hy.1
    · next h => rw [ite_eq_right h]; exact hy

theorem SectionSelection.trial (h : SectionSelection p K S) (hd : RootDomain p δ)
    (hη : rootLip p * (2*p.r) ≤ η) (he : e ∈ Ioc 0 S.ε₀) (hn : 0 < n) :
    Trial p n e η (S.A e) (S.m e n) := by
  obtain ⟨hk,⟨_,_,_,hs⟩,_,_,hh⟩ := h
  obtain ⟨hu,_,ht,_⟩ := (hs e he).2 n
  exact ((hh e he).2 n).2.trial hd (hk.entrances n) hn hη
    (fun w hw hl t ht => (hu w hw hl t ht).1) (fun x hx j hj => (ht x hx j hj).1)

theorem Sections.all_trials (hs : Sections p) (hh : 1/2 < p.h)
    (hL : 0 < p.L) (hK : AlgebraBound p K) (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), let a := {p with r := r}
      ∀ S, SectionSelection a K S → ∀ e ∈ Ioc 0 S.ε₀, ∀ n : ℕ, 0 < n →
        Trial a n e η (S.A e) (S.m e n) := by
  obtain ⟨δ,_,hd⟩ := hs.root_domain hh hL hK
  have ht : ∀ᶠ r in 𝓝[>] (0:ℝ), rootLip p * (2*r) ≤ η :=
    ((show Continuous (fun r : ℝ => rootLip p * (2*r)) by fun_prop).continuousAt (x := 0)
      |>.eventually (eventually_le_nhds (by simpa using hη))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hd,ht] with r hd ht
  dsimp only
  exact fun S h e he n hn => h.trial hd ht he hn

end FoldManifolds
