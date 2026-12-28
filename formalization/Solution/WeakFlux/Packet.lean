module
public import Solution.WeakFlux.Return
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coupled bounds for the original packet and its linear response
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {a₀ b₀ c₀ U₀ V₀ H₀ C₀ : ℝ} {X₀ X₁ Z W₀ W₁ Y Y₀ : ℝ → X}
variable {f₀ f₁ f₂ : ℝ → X}

theorem PacketBound.uniform (h : PacketBound l u a d x y) (hd : 0 < d)
    (ha : 0 ≤ a) (hT : 1/d ≤ T) (hk : a*T ≤ 1/4) (ht : t ∈ Icc l u) :
    ‖x t‖ ≤ 2*‖x l‖ := by
  have hi := h.error t ht
  have he := (h.heat _ ht).trans (mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hd.le) (sub_nonneg.mpr ht.1))))
  have hm := (mul_le_mul_of_nonneg_left hT ha).trans hk
  rw [← mul_one_div ‖x l‖] at hi
  linarith only [mul_le_mul_of_nonneg_right hm (norm_nonneg (x l)),hi,he,norm_le_norm_sub_add
    (x t) (y t)]

/-- The small coefficient bounds the factors in both difference equations.
The field x is the nonlinear response to the packet, y the linear response
and z the change of chart orbit. Only the two differences at the right edge
are prescribed. -/
structure FluxTest (p : Data) (n : ℕ) (ν : ℕ → ℝ) (S : ℕ → Prop)
    (l u a b d i C T N : ℝ) (x y z G f₀ f₁ f₂ U : ℝ → X) : Prop where
  order : i ∈ Icc (-p.h) p.h
  hh : 1/2 < p.h
  hL : 0 < p.L
  ha : 0 ≤ a
  hb : 0 ≤ b
  hd : 0 < d
  hC : 1 ≤ C
  large : 1/d ≤ T
  span : u-l ≤ T
  small : a*productScale p*C*T ≤ 1/4
  forward : ∀ j, 0 ≤ ν j
  mixed : MixedEdges (fun j => ν j+-b) S
  raw : Diffusion ν l u x f₀
  linear : Diffusion ν l u y f₁
  chart : Diffusion ν l u z f₂
  free : Diffusion ν l u G 0
  equal : G l = x l
  start : y l = x l
  size : ‖x l‖ ≤ 1
  tail : ∀ j, d ≤ ν j+-b ∨ x l j = 0
  end_linear : ∀ j, S j → y u j = 0
  terminal : ∀ j, S j → (x-z) u j = 0
  chart_bound : ∀ t ∈ Icc l u, ‖z t‖ ≤ N
  coeff : ∀ t ∈ Icc l u, ‖U t‖ ≤ C
  strong : ∀ t ∈ Icc l u, ‖f₀ t‖ ≤ a*productScale p*C*‖x t‖
  weak : ∀ t ∈ Icc l u, ‖roll p i b l f₁ t‖ ≤ a*productScale p*C*‖roll p i b l y t‖
  residual : ∀ t ∈ Icc l u, (f₀-f₂-f₁) t =
    slowProduct p n a (U t) ((x-z-y) t) + slowProduct p n a (x t+z t) (y t)

namespace FluxTest
variable (h : FluxTest p n ν S l u a b d i C T N x y z G f₀ f₁ f₂ U)
include h

theorem nonneg : 0 ≤ a*productScale p*C :=
  mul_nonneg (mul_nonneg h.ha (productScale_nonneg _)) (by linarith [h.hC])

theorem price : a*productScale p ≤ a*productScale p*C :=
  le_mul_of_one_le_right (mul_nonneg h.ha (productScale_nonneg _)) h.hC

theorem absorb : a*productScale p*C*(u-l) ≤ 1/4 :=
  (mul_le_mul_of_nonneg_left h.span h.nonneg).trans h.small

theorem strong_packet : PacketBound l u (a*productScale p*C) d x G :=
  h.raw.packet h.free (S := fun _ => False) ⟨fun _ hj => hj.elim,fun j _ => h.forward j⟩
    h.nonneg h.absorb h.strong (fun _ hj => hj.elim) h.equal h.hd (fun j =>
      (h.tail j).imp_left (fun hi => by linarith [h.hb]))

theorem weak_packet : PacketBound l u (a*productScale p*C) d
    (roll p i b l y) (roll p i b l G) := by
  have hs := h.order.2
  refine (h.linear.roll hs b).packet (h.free.roll_free hs b) h.mixed
    h.nonneg h.absorb h.weak (fun j hj => ?_) ?_ h.hd fun j => ?_
  · simp [roll_coord hs,h.end_linear j hj]
  · rw [roll_start,roll_start,h.equal,h.start]
  · exact (h.tail j).imp_right fun hj => by simp [roll_coord hs,h.start,hj]

theorem weak_size : ‖roll p i b l y l‖/d ≤ T := by
  rw [roll_start,h.start]
  exact (div_le_div_of_nonneg_right ((norm_lower_le p h.order.2 _).trans h.size) h.hd.le).trans
    h.large

theorem peak (ht : t ∈ Icc l u) : ‖x t‖ ≤ 2*‖x l‖ :=
  h.strong_packet.uniform h.hd h.nonneg h.large h.small ht

theorem allowance : 0 ≤ N :=
  (norm_nonneg _).trans (h.chart_bound _ (left_mem_Icc.mpr h.raw.order))

end FluxTest

end FoldManifolds
