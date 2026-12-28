module
public import Solution.History.SmoothGraph
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Composition of bounded derivatives on arbitrary domains
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {V Y Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Set V} {σ α β M N : ℝ} {x z : V} {k : ℕ} {f g : V → ℝ → Y}

variable {T : Set Y} {a b : V → Y} {c : Y → Z}

namespace JetBounds

theorem restrict (h : JetBounds S k M a) {S' : Set V} (hs : S' ⊆ S) : JetBounds S' k M a :=
  ⟨h.nn,fun x hx => h.smooth x (hs hx),fun x hx => h.bound x (hs hx)⟩

theorem add (ha : JetBounds S k M a) (hb : JetBounds S k N b) : JetBounds S k (M+N) (a+b) := by
  refine ⟨add_nonneg ha.nn hb.nn,fun x hx => (ha.smooth x hx).add (hb.smooth x hx),
    fun x hx i hi => ?_⟩
  rw [iteratedFDeriv_add_apply ((ha.smooth x hx).of_le (by exact_mod_cast hi))
    ((hb.smooth x hx).of_le (by exact_mod_cast hi))]
  exact (norm_add_le _ _).trans (add_le_add (ha.bound _ hx i hi) (hb.bound _ hx i hi))

theorem map (ha : JetBounds S k M a) (L : Y →L[ℝ] Z) :
    JetBounds S k (‖L‖*M) (L ∘ a) := by
  refine ⟨mul_nonneg (norm_nonneg _) ha.nn,
    fun x hx => L.contDiff.contDiffAt.comp x (ha.smooth x hx),fun x hx i hi => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left (ha.smooth x hx) (by exact_mod_cast hi)).trans
    (mul_le_mul_of_nonneg_left (ha.bound _ hx i hi) (norm_nonneg _))

theorem clm (L : V →L[ℝ] Y) (hm : 0 ≤ M) (hb : ∀ x ∈ S, ‖L x‖ ≤ M) :
    JetBounds S k (M+‖L‖) L := by
  refine ⟨add_nonneg hm (norm_nonneg _),fun _ _ => L.contDiff.contDiffAt,fun x hx i _ => ?_⟩
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero]; exact (hb _ hx).trans (le_add_of_nonneg_right (norm_nonneg _))
  | succ i =>
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ L = fun _ => L from funext fun x => L.hasFDerivAt.fderiv]
    cases i with
    | zero => rw [norm_iteratedFDeriv_zero]; exact le_add_of_nonneg_left hm
    | succ i => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]; positivity

theorem positive_order_comp
    (ha : ContDiffAt ℝ k a x) (hc : ContDiffAt ℝ k c (a x)) (hm : 1 ≤ M)
    (h₁ : ∀ i : ℕ, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i a x‖ ≤ M)
    (h₂ : ∀ i : ℕ, i ≤ k → ‖iteratedFDeriv ℝ i c (a x)‖ ≤ N) :
    ‖iteratedFDeriv ℝ k (c ∘ a) x‖ ≤ k.factorial*N*M^k := by
  obtain ⟨u,hu,ha'⟩ := ha.contDiffOn le_rfl (by simp)
  obtain ⟨w,hw,hc'⟩ := hc.contDiffOn le_rfl (by simp)
  obtain ⟨t,ht,ht',hxt⟩ := _root_.mem_nhds_iff.mp hw
  obtain ⟨s,hs,hs',hxs⟩ := _root_.mem_nhds_iff.mp (inter_mem hu
    (ha.continuousAt (ht'.mem_nhds hxt)))
  have hs₁ := hs'.uniqueDiffOn (𝕜 := ℝ)
  have ht₁ := ht'.uniqueDiffOn (𝕜 := ℝ)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs₁ (hc.comp x ha) hxs]
  refine norm_iteratedFDerivWithin_comp_le (hc'.mono ht)
    (ha'.mono (hs.trans inter_subset_left)) le_rfl ht₁ hs₁
    (fun _ hy => (hs hy).2) hxs (fun i hi => ?_) (fun i hi hik => ?_)
  · rw [iteratedFDerivWithin_eq_iteratedFDeriv ht₁ (hc.of_le (by exact_mod_cast hi)) hxt]
    exact h₂ i hi
  · rw [iteratedFDerivWithin_eq_iteratedFDeriv hs₁ (ha.of_le (by exact_mod_cast hik)) hxs]
    exact (h₁ i hi hik).trans (le_self_pow₀ hm (by omega))

theorem comp_bound (hc : JetBounds T k N c) (ha : ∀ x ∈ S, ContDiffAt ℝ k a x)
    (ht : MapsTo a S T)
    (h₁ : ∀ x ∈ S, ∀ i : ℕ, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i a x‖ ≤ M) :
    JetBounds S k (k.factorial*N*(max 1 M)^k) (c ∘ a) := by
  have hn := hc.nn
  have hm : 1 ≤ max 1 M := le_max_left _ _
  have hp := zero_lt_one.trans_le hm
  refine ⟨by positivity,fun x hx => (hc.smooth _ (ht hx)).comp x (ha x hx),fun x hx i hi => ?_⟩
  have hic : (i : ℕ∞ω) ≤ k := by exact_mod_cast hi
  refine (positive_order_comp ((ha x hx).of_le hic) ((hc.smooth _ (ht hx)).of_le hic) hm
    (fun j hj hj' => (h₁ x hx j hj (hj'.trans hi)).trans (le_max_right _ _))
    (fun j hj => hc.bound _ (ht hx) j (hj.trans hi))).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hn)
    (pow_le_pow_right₀ hm hi) (by positivity) (by positivity)

theorem comp (hc : JetBounds T k N c) (ha : JetBounds S k M a) (ht : MapsTo a S T) :
    JetBounds S k (k.factorial*N*(max 1 M)^k) (c ∘ a) :=
  hc.comp_bound ha.smooth ht (fun x hx i _ hi => ha.bound x hx i hi)

theorem precomp (hc : JetBounds T k N c) (L : V →L[ℝ] Y) (ht : MapsTo L S T) :
    JetBounds S k (k.factorial*N*(max 1 ‖L‖)^k) (c ∘ L) := by
  refine hc.comp_bound (fun x _ => L.contDiff.contDiffAt) ht (fun x _ i hi _ => ?_)
  cases i with
  | zero => omega
  | succ i =>
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ L = fun _ => L from funext fun x => L.hasFDerivAt.fderiv]
    cases i with
    | zero => rw [norm_iteratedFDeriv_zero]
    | succ i => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]; positivity

end JetBounds

end FoldManifolds
