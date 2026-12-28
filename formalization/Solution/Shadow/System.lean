module
public import Solution.Shadow.Ball
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integral equations on weighted continuous paths for an adjusted entrance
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

abbrev ShadowPath (T : ℝ) := C(Icc (0:ℝ) T,X × X)

structure ShadowData (p : Data) (e a L N α T R : ℝ)
    (D : ℝ → X × X → X × X) (I : X → X) : Prop extends ShadowScale p e a L N α where
  nonempty : 0 ≤ T
  radius : 0 < R
  cont : ContinuousOn (fun v : ℝ × X × X => D v.1 v.2) (Icc 0 T ×ˢ univ)
  zero : ∀ t ∈ Icc 0 T, D t 0 = 0
  loads : ∀ t ∈ Icc 0 T, ∀ x, ‖x‖ ≤ R → ∀ y, ‖y‖ ≤ R →
    ‖(D t x).1 - (D t y).1‖ ≤ (L-6*a)*‖x-y‖ ∧ ‖(D t x).2 - (D t y).2‖ ≤ N*e*‖x-y‖
  initial : ∀ x, ‖x‖ ≤ R → ∀ y, ‖y‖ ≤ R → ‖I x-I y‖ ≤ a/L*‖x-y‖

namespace ShadowData
variable (q : ShadowData p e a L N α T R D I) {u v : ShadowPath T}

def clockAt (t : ℝ) := projIcc 0 T q.nonempty t
def signal (u : ShadowPath T) (t : ℝ) := D (q.clockAt t) (u (q.clockAt t))
def input (u : ShadowPath T) := I (u ⟨0,left_mem_Icc.mpr q.nonempty⟩).2
def fastRate (p : Data) (L α : ℝ) (j : ℕ) := μ p j + (L-α)
def slowRate (p : Data) (e α : ℝ) (j : ℕ) := e*μ p j-α

theorem at_time (u : ShadowPath T) (ht : t ∈ Icc 0 T) :
    q.signal u t = D t (u ⟨t,ht⟩) := by
  simp only [signal,clockAt,projIcc_of_mem q.nonempty ht]

theorem signal_cont (u : ShadowPath T) : Continuous (q.signal u) :=
  q.cont.comp_continuous (f := fun t => ((q.clockAt t).val,u (q.clockAt t)))
    ((continuous_subtype_val.comp (continuous_projIcc (h := q.nonempty))).prodMk
      (u.continuous.comp (continuous_projIcc (h := q.nonempty)))) (fun t => ⟨(q.clockAt t).property,trivial⟩)

def update (u : ShadowPath T) : ShadowPath T where
  toFun t :=
    (driven (fastRate p L α) T (q.input u) (Prod.fst ∘ q.signal u) t,
     green (slowRate p e α) 0 T (Prod.snd ∘ q.signal u) t)
  continuous_toFun :=
    ((driven_cont _ _ _ (q.signal_cont u).fst).prodMk
      (green_continuous _ _ _ (q.signal_cont u).snd)).comp continuous_subtype_val

end ShadowData


namespace ShadowData
variable (q : ShadowData p e a L N α T R D I) {u v : ShadowPath T}
include q

theorem rate (j : ℕ) : L - 4*a ≤ fastRate p L α j := by
  unfold fastRate; linarith [μ_nonneg p j,q.high]

theorem side_bound (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (ht : t ∈ Icc 0 T) :
    ‖(q.signal u t).1 - (q.signal v t).1‖ ≤ (L-6*a)*‖u-v‖ ∧
    ‖(q.signal u t).2 - (q.signal v t).2‖ ≤ N*e*‖u-v‖ := by
  rw [q.at_time u ht,q.at_time v ht]
  let z : Icc (0:ℝ) T := ⟨t,ht⟩
  have hi := q.loads t ht (u z) ((u.norm_coe_le_norm _).trans hu)
    (v z) ((v.norm_coe_le_norm _).trans hv)
  have hh : ‖u z-v z‖ ≤ ‖u-v‖ := (u-v).norm_coe_le_norm _
  exact ⟨hi.1.trans (mul_le_mul_of_nonneg_left hh (by linarith [q.fast,q.scale])),
    hi.2.trans (mul_le_mul_of_nonneg_left hh (mul_pos q.pos q.entry).le)⟩

theorem input_bound (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖q.input u - q.input v‖ ≤ a/L*‖u-v‖ := by
  let t : Icc (0:ℝ) T := ⟨0,left_mem_Icc.mpr q.nonempty⟩
  exact (q.initial (u t).2 ((norm_snd_le _).trans ((u.norm_coe_le_norm _).trans hu))
    (v t).2 ((norm_snd_le _).trans ((v.norm_coe_le_norm _).trans hv))).trans
      (mul_le_mul_of_nonneg_left ((norm_snd_le (u t-v t)).trans ((u-v).norm_coe_le_norm _))
        (div_pos q.scale q.upper_pos).le)

theorem slow_bound (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (t : Icc (0:ℝ) T) :
    ‖(q.update u t).2 - (q.update v t).2‖ ≤ shadowFactor p a N * Real.sqrt e * ‖u-v‖ := by
  rw [← q.slow_gain]
  exact green_bound q.gap_pos q.gap (q.signal_cont u).snd (q.signal_cont v).snd
    (fun _ ht => (q.side_bound hu hv ht).2) t.property

end ShadowData


end FoldManifolds
