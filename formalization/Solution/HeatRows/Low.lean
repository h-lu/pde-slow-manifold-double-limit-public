module
public import Solution.HeatRows.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The high heat packet and its linearized and nonlinear remainders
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

structure PacketBound (l u a d : ℝ) (x y : ℝ → X) : Prop where
  same : y l = x l
  heat : ∀ t ∈ Icc l u, ‖y t‖ ≤ ‖x l‖*Real.exp (-d*(t-l))
  cost : Area l u (‖x l‖/d) (fun t => ‖y t‖)
  total : Area l u (2*(‖x l‖/d)) (fun t => ‖x t‖)
  error : ∀ t ∈ Icc l u, ‖x t-y t‖ ≤ 4*(a*(‖x l‖/d))

theorem Diffusion.packet (h : Diffusion ν l u x f) (hy : Diffusion ν l u y 0)
    (hS : MixedEdges ν S) (ha : 0 ≤ a) (hc : a*(u-l) ≤ 1/4)
    (hf : ∀ r ∈ Icc l u, ‖f r‖ ≤ a*‖x r‖)
    (he : ∀ k, S k → x u k = 0) (hx : y l = x l)
    (hd : 0 < d) (hv : ∀ k, d ≤ ν k ∨ x l k = 0) :
    PacketBound l u a d x y := by
  have hv' : ∀ k, d ≤ ν k ∨ y l k = 0 := by rwa [hx]
  have h₀ : edgeNorm S l u (x-y) = 0 := by
    have ht : selectRows S ((x-y) u) = 0 := by
      apply eq_of_coords
      intro k
      rw [selectRows_apply]
      split
      · next hk =>
        have hi := (hv' k).resolve_left (not_le.mpr ((hS.1 _ hk).trans_lt hd))
        rw [Pi.sub_apply,lp.coeFn_sub,Pi.sub_apply,he _ hk,
          hy.between (left_mem_Icc.mpr h.order) (right_mem_Icc.mpr h.order),response]
        simp [hi]
      · rfl
    rw [edgeNorm,ht,Pi.sub_apply,hx,sub_self,map_zero,norm_zero,add_zero]
  have hg := hy.tail_area hd hv'
  rw [hx] at hg
  obtain ⟨hv₀,hw⟩ := (h.sub hy).absorb_zero hS ha hc hg (fun r hr => by
    rw [Pi.sub_apply,Pi.zero_apply,sub_zero,Pi.sub_apply]
    exact (hf r hr).trans (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) ha)) h₀
  refine ⟨hx,fun t ht => by simpa only [hx] using hy.tail_decay hv' ht,hg,?_,hv₀⟩
  rw [two_mul]
  exact (hw.add hg h.order).majorize h.order h.cont.norm fun t _ =>
    ⟨norm_nonneg _,norm_le_norm_sub_add _ _⟩

end FoldManifolds
