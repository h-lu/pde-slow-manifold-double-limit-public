module
public import Solution.OrdersUp.Modes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A fixed reaction box for the elliptic and the parabolic estimates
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

structure SmoothBox (p : Data) (l : ℕ) (K b C : ℝ) : Prop extends CutDomain p l K b C where
  root : |ub p| < p.d
  radius : 2*p.r ≤ p.d
  small : rootLip p*(2*p.r) ≤ p.d

theorem CutDomain.smooth_box (h : CutDomain p l K b C) (hr : |ub p| < p.d) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), SmoothBox {p with r := r} l K b C := by
  have ht := tendsto_nhdsWithin_of_tendsto_nhds
    (show Tendsto (fun r : ℝ => 2*r) (𝓝 0) (𝓝 0) by
      simpa using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).const_mul 2)
    (s := Ioi (0:ℝ))
  have hu := ht.const_mul (rootLip p)
  rw [mul_zero] at hu
  filter_upwards [ht.eventually (ge_mem_nhds h.scale),hu.eventually (ge_mem_nhds h.scale)]
    with r hr' hs using ⟨h.resize _,hr,hr',hs⟩

theorem SmoothBox.base (h : SmoothBox p l K b C) (hd : RootDomain p δ)
    (hg : EntranceData p n κ) (hw : u ∈ ballN n (2*p.r)) :
    FieldBox K b 0 (basePair p κ u) := by
  have h₀ := h.entry
  have h₁ := h.scale
  have h₂ : ‖baseField p κ u‖ ≤ 2*p.b+2*p.d := by
    have hv := (hd.magnitude hg hw).trans
      ((mul_le_mul_of_nonneg_left hw.2.le (zero_le_one.trans hd.lip)).trans h.small)
    have hi := norm_le_norm_sub_add (baseField p κ u) (flat (ub p))
    rw [norm_flat] at hi
    linarith [h.root]
  have h₃ : ‖atBase p u‖ ≤ 2*p.b+2*p.d := by
    have hi := norm_add_le (flat p.b) (ext u)
    rw [norm_flat,abs_of_pos h₀,norm_ext] at hi
    unfold atBase vOf
    linarith [h.radius,hw.2]
  exact ⟨(mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans h.alg.1)).trans h.margin.le,
    (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans h.alg.1)).trans h.margin.le,
    by rw [abs_zero]; exact h.budget.1.le⟩

theorem CutDomain.up_budget (h : CutDomain p l K b C) (d : ℕ) :
    ∃ m : ℕ, ∃ H, p.h+d ≤ m ∧ Budget m b H p.R := by
  obtain ⟨H,hH⟩ := h.budget.2.2.1.budget h.budget.1 ⌈p.h+d⌉₊
  exact ⟨_,H,Nat.le_ceil _,hH⟩

end FoldManifolds
