module
public import Solution.Plane.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The one line present in each low row of the homogeneous lift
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

variable {U : ℝ} {P Q : Col} {α₀ : ℝ}

def flatLift (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical) (t : ℝ) (v : D) :=
  v.fst • homVelocity p e A t + (pureColumn p n e τ A k v.snd t + missingSlow n v.snd)

def lowRatio (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical) (t : ℝ) (m : ℕ) :=
  if m = 0 then p.R.f (rowPoint p A e t)/(-e)
  else if keeps n m then waveRatio p n e τ A k m t else 0

theorem FreePlane.full (h : FreePlane p n e τ a k w t P) (v : D) :
    P v = v.fst • freeVelocity p n e τ a k w t +
      (freeColumn p n e τ a k w v.snd t + missingSlow n v.snd) := by
  have hv : v = v.fst • par 1 0 + par 0 v.snd := by
    change v = par (v.fst*1) (v.fst • (0:W)) + _
    simp only [mul_one,smul_zero,par_add,add_zero,zero_add]; rfl
  conv_lhs => rw [hv,map_add,map_smul,h.time,h.label]

theorem missing_snd (n m : ℕ) (w : W) :
    (missingSlow n w).snd m = if keeps n m then 0 else ext w m := by
  rw [missingSlow_apply,pt_snd,show ext (w-clip n w) = ext w-ext (clip n w) from map_sub extLI _ _,
    ext_clip,lp.coeFn_sub,Pi.sub_apply,P_apply]
  split <;> simp

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

theorem at_origin (hp : FreePlane p n e τ (A τ) k 0 t P) (ht : t ∈ Ioo τ T) (v : D) :
    P v = flatLift p n e τ A k t v := by
  have hh : homVelocity p e A t = freeVelocity p n e τ (A τ) k 0 t := by
    rw [freeVelocity,g.centered_time ht,homVelocity,singlePair]
    have ha (a : ℝ) : a • axis 0 = flat a := by
      refine eq_of_coords (fun j => ?_)
      by_cases hj : j = 0 <;> simp [hj,flat_apply]
    rw [ha,ha]
    apply pt_ext <;> simp
  rw [hp.full,flatLift,hh]; rfl

theorem flat_rows (ht : t ∈ Icc τ T) (v : D) (m : ℕ) :
    let y := flatLift p n e τ A k t v
    let r := lowRatio p n e τ A k t m
    y.fst m = r*y.snd m := by
  intro y r
  unfold y flatLift r lowRatio
  simp only [WithLp.add_fst,WithLp.add_snd,WithLp.smul_fst,WithLp.smul_snd,lp.coeFn_add,
    lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,missing_snd,homVelocity]
  have hf : (missingSlow n v.snd).fst m = 0 := by rw [missingSlow_apply,pt_fst]; rfl
  rw [hf,add_zero]
  split
  next hm =>
    subst m
    rw [singlePair_fst,singlePair_snd,g.mean_slow _ ht,g.mean_fast _ ht]
    simp only [ext_zero_apply,ite_self,add_zero]
    rw [mul_left_comm,div_mul_cancel₀ _ (neg_ne_zero.mpr g.small.1.ne')]
  next hm =>
    rw [(singlePair_zero hm _ _).1,(singlePair_zero hm _ _).2,mul_zero,zero_add,zero_add]
    by_cases hk : keeps n m
    · rw [ite_eq_left hk,ite_eq_left hk,add_zero,(g.frequency _ (Nat.pos_of_ne_zero hm) hk ht).1,
        (g.frequency _ (Nat.pos_of_ne_zero hm) hk ht).2,g.ratio_row (Nat.pos_of_ne_zero hm) hk ht]
      ring
    rw [ite_eq_right hk,zero_mul,(g.outside _ hk ht).1]

theorem normal_origin (hp : FreePlane p n e τ (A τ) k 0 t P) (ht : t ∈ Ioo τ T) (m : ℕ) :
    NormalRow P m 0 := by
  refine ⟨lowRatio p n e τ A k t m,fun v => ?_⟩
  rw [g.at_origin hp ht v,g.flat_rows (Ioo_subset_Icc_self ht) v m,sub_self,abs_zero,zero_mul]

end WaveLaunch

end FoldManifolds
