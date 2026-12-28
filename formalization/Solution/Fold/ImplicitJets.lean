module
public import Solution.Fold.JetTools
public import Solution.Fold.Implicit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative implicit differentiation, uniformly in the rank
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : Set V} {T : Set (V × ℝ)} {x : V} {R C B m : ℝ} {k : ℕ}
  {F : V × ℝ → ℝ} {u : V → ℝ}

variable [CompleteSpace V]

theorem implicit_bound_step {u : ℕ → V → ℝ} {F : ℕ → V × ℝ → ℝ}
    (ho : IsOpen S) (hr : 0 ≤ R) (hs : ∀ x ∈ S, ‖x‖ ≤ R)
    (h : ∀ n, ImplicitZero S B m (F n) (u n)) (hf : ∀ n, JetBounds T (k+1) C (F n))
    (ht : ∀ n, ∀ x ∈ S, (x,u n x) ∈ T) {M : ℝ} (hu : ∀ n, JetBounds S k M (u n)) :
    ∃ N, ∀ n, JetBounds S k N (fderiv ℝ (u n)) := by
  let v := (ContinuousLinearMap.apply ℝ ℝ) ((0:V),(1:ℝ))
  let q : ((V × ℝ) →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] ℝ := (ContinuousLinearMap.inl ℝ V ℝ).precomp ℝ
  have hI := JetBounds.clm (k := k) (ContinuousLinearMap.id ℝ V) hr hs
  have hg (n) := hI.pair (hu n)
  have hd (n) := (hf n).derivative.comp (hg n) (fun x hx => ht n x hx)
  have hv (n) := (hd n).map v
  have hq (n) := (hd n).map q
  let W := ‖v‖*C
  let J := Icc (-W) (-m)
  let f := fun t : ℝ => -t⁻¹
  have hj : ∀ x ∈ J, ContDiffAt ℝ k f x := by
    intro x hx
    have hx' := hx.2.trans_lt (neg_lt_zero.mpr (h 0).pos)
    exact (contDiffAt_inv ℝ hx'.ne).neg
  obtain ⟨U,hU⟩ := JetBounds.compact isCompact_Icc hj
  have hv' (n) (x) (hx : x ∈ S) : verticalD (F n) (x,u n x) ∈ J := by
    refine ⟨?_,(h n).slope _ hx⟩
    have he := v.le_of_opNorm_le le_rfl (fderiv ℝ (F n) (x,u n x))
    have hn := he.trans (mul_le_mul_of_nonneg_left
      ((hf n).derivative.norm_le (ht n x hx)) (norm_nonneg _))
    exact (abs_le.mp hn).1
  have hs' (n) := (hU.comp (hv n) (fun x hx => hv' n x hx)).smul (hq n) ho
  refine ⟨_,fun n => (hs' n).congr ho (fun x hx => ?_)⟩
  have hh := (hf n).smooth _ (ht n x hx)
  rw [Nat.cast_succ] at hh
  exact ((h n).formula ho hx hh).symm

theorem implicit_uniform {u : ℕ → V → ℝ} {F : ℕ → V × ℝ → ℝ}
    (ho : IsOpen S) (hr : 0 ≤ R) (hs : ∀ x ∈ S, ‖x‖ ≤ R) (hb : 0 ≤ B)
    (h : ∀ n, ImplicitZero S B m (F n) (u n)) (hf : ∀ n, JetBounds T (k+1) C (F n))
    (ht : ∀ n, ∀ x ∈ S, (x,u n x) ∈ T) :
    ∃ N, ∀ n, JetBounds S (k+1) N (u n) := by
  have ha (n x) (hx : x ∈ S) : ContDiffAt ℝ (↑(k+1:ℕ)) (u n) x := by
    have hh := (hf n).smooth _ (ht n x hx)
    rw [Nat.cast_succ] at hh ⊢
    exact (h n).smooth ho hx hh
  have hi (i : ℕ) (hi : i ≤ k+1) : ∃ N, ∀ n, JetBounds S i N (u n) := by
    induction i with
    | zero =>
      refine ⟨B,fun n => ⟨hb,fun x hx => (ha _ _ hx).of_le (by simp),fun x hx j hj => ?_⟩⟩
      rw [Nat.eq_zero_of_le_zero hj,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      exact ((h n).size _ hx).le
    | succ i ih =>
      obtain ⟨M,hM⟩ := ih (by omega)
      obtain ⟨N,hN⟩ := implicit_bound_step ho hr hs h (fun n => (hf n).mono hi le_rfl) ht hM
      refine ⟨B+N,fun n => ⟨add_nonneg hb (hN n).nn,
        fun x hx => (ha _ _ hx).of_le (by exact_mod_cast hi),fun x hx j hj => ?_⟩⟩
      cases j with
      | zero =>
        rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
        exact ((h n).size _ hx).le.trans (le_add_of_nonneg_right (hN n).nn)
      | succ j =>
        rw [← norm_iteratedFDeriv_fderiv]
        exact ((hN n).bound x hx j (Nat.le_of_succ_le_succ hj)).trans (le_add_of_nonneg_left hb)
  exact hi _ le_rfl

end FoldManifolds
