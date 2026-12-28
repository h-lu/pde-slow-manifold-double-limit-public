module
public import Solution.Shadow.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differential equations and retained supports of a fixed point
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n i j : ℕ} {K b C M e t u T a h v α β R L H σ N ι τ d δ r s : ℝ}
  {x y z : E} {X₀ X₁ : X} {w : W} {m : Frame} {S : Family} {Y Z F G : Path}
  {ν : ℕ → ℝ} {f g : ℝ → X}
variable {D : ℝ → X × X → X × X} {I : X → X}

abbrev Twin := X × X

def twin (z : Twin) := pt z.1 z.2

structure WeightedCorrection (p : Data) (n : ℕ) (e a L N α T R : ℝ)
    (D : ℝ → Twin → Twin) (I : X → X) (V : ℝ → Twin) : Prop where
  size : ∀ t ∈ Icc 0 T, ‖V t‖ ≤ R ∧ ‖V t‖ ≤ L/a * ‖I 0‖ ∧
    ‖(V t).2‖ ≤ shadowFactor p a N * Real.sqrt e * (L/a * ‖I 0‖)
  support : ∀ t ∈ Icc 0 T, fluc n (twin (V t))
  start : (V 0).1 = I (V 0).2
  fast : Diffusion (ShadowData.fastRate p L α) 0 T (fun t => (V t).1)
    (fun t => (D t (V t)).1)
  slow : Diffusion (ShadowData.slowRate p e α) 0 T (fun t => (V t).2)
    (fun t => (D t (V t)).2)

theorem Diffusion.load_eq {T : ℝ} (h : Diffusion ν 0 T f g) {g' : ℝ → X}
    (heq : EqOn g' g (Icc 0 T)) : Diffusion ν 0 T f g' :=
  ⟨h.order,h.cont,h.load.congr heq,fun t ht j => by
    rw [heq (Ioo_subset_Icc_self ht)]; exact h.ode _ ht j⟩

theorem Diffusion.unsupported (h : Diffusion ν 0 T f g)
    (h₀ : f 0 j = 0) (hg : ∀ t ∈ Icc 0 T, g t j = 0)
    (ht : t ∈ Icc 0 T) : f t j = 0 := by
  have hh : Heat (ν j) 0 T (fun t => f t j) (fun t => g t j) :=
    heat_of_ode ((coeffCL j).continuous.comp_continuousOn h.cont)
      ((coeffCL j).continuous.comp_continuousOn h.load) (fun _ ht => h.ode _ ht _)
  exact hh.zero_of_data h₀ hg ht

namespace ShadowData
variable (q : ShadowData p e a L N α T R D I) {u : ShadowPath T}

def path (u : ShadowPath T) (t : ℝ) : Twin :=
  (driven (fastRate p L α) T (q.input u) (Prod.fst ∘ q.signal u) t,
   green (slowRate p e α) 0 T (Prod.snd ∘ q.signal u) t)

theorem path_eq (hu : q.update u = u) (ht : t ∈ Icc 0 T) : q.path u t = u ⟨t,ht⟩ :=
  congrArg (fun v : ShadowPath T => v ⟨t,ht⟩) hu

theorem path_signal (hu : q.update u = u) (ht : t ∈ Icc 0 T) :
    q.signal u t = D t (q.path u t) := by rw [q.path_eq hu ht,q.at_time u ht]

theorem path_fast (hu : q.update u = u) :
    Diffusion (fastRate p L α) 0 T (fun t => (q.path u t).1)
      (fun t => (D t (q.path u t)).1) :=
  (driven_diffusion (fun j => q.margin.le.trans (q.rate j)) q.nonempty
    (q.input u) (q.signal_cont u).fst).load_eq (fun _ ht => (congrArg Prod.fst
      (q.path_signal hu ht)).symm)

theorem path_slow (hu : q.update u = u) :
    Diffusion (slowRate p e α) 0 T (fun t => (q.path u t).2)
      (fun t => (D t (q.path u t)).2) :=
  (green_diffusion q.nonempty (q.signal_cont u).snd (slowRate p e α)).load_eq
    (fun _ ht => (congrArg Prod.snd (q.path_signal hu ht)).symm)

theorem path_start (hu : q.update u = u) : (q.path u 0).1 = I (q.path u 0).2 := by
  have hh : (q.path u 0).1 = q.input u :=
    driven_initial (fun j => q.margin.le.trans (q.rate j)) q.nonempty
      (q.input u) (q.signal_cont u).fst
  rw [hh,q.path_eq hu (left_mem_Icc.mpr q.nonempty)]
  rfl

theorem path_unsupported (hu : q.update u = u) (ht : t ∈ Icc 0 T)
    (hj : ∀ t ∈ Icc 0 T, ∀ x, (D t x).2 j = 0) : (q.path u t).2 j = 0 := by
  refine (green_apply (slowRate p e α) ht (q.signal_cont u).snd j).trans ?_
  refine response_zero ht (edge_mem q.nonempty _) (fun s hs => ?_) _
  dsimp only
  rw [q.path_signal hu hs]
  exact hj s hs _

include q in
theorem correction (hI : ‖I 0‖ ≤ a/L*R) (hs : ∀ x, P n (I x) = I x)
    (hf : ∀ t ∈ Icc 0 T, ∀ x, fluc n (twin (D t x))) :
    ∃ V, WeightedCorrection p n e a L N α T R D I V := by
  obtain ⟨u,hu,hr,hb,hz⟩ := q.fixed hI
  refine ⟨q.path u,fun t ht => ?_,fun t ht => ?_,q.path_start hu,q.path_fast hu,q.path_slow hu⟩
  · rw [q.path_eq hu ht]
    exact ⟨(u.norm_coe_le_norm _).trans hr,(u.norm_coe_le_norm _).trans hb,
      (hz _).trans (mul_le_mul_of_nonneg_left hb
       (mul_nonneg (div_nonneg (by linarith [q.pos]) q.unit.le) (Real.sqrt_nonneg _)))⟩
  refine ⟨⟨P_eq_iff.mpr fun j hj => ?_,P_eq_iff.mpr fun j hj =>
    q.path_unsupported hu ht (fun _ hs x => P_eq_iff.mp (hf _ hs x).1.2 j hj)⟩,
    q.path_unsupported (j := 0) hu ht (fun _ hs x => (hf _ hs x).2)⟩
  exact (q.path_fast hu).unsupported (by
    dsimp only; rw [q.path_start hu]; exact P_eq_iff.mp (hs _) j hj)
    (fun t ht => P_eq_iff.mp (hf t ht _).1.1 j hj) ht

end ShadowData

end FoldManifolds
