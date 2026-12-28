module
public import Solution.Frozen.Differential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perturbing the fast derivative without a rank-dependent loss
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K A V Y Z L M A' V' a v : ℝ} {b θ : ℝ → ℝ} {R : Reaction}
  {x : D} {w : Phase} {y : Phase × D} {n k : ℕ}

variable {A₁ A₂ V₁ V₂ r : ℝ} {F : Phase × D → Phase}

theorem SectionBox.phase_rate (h : SectionBox p A V L b)
    (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
    (he : ZeroExtension p A₂ V₂ R) (hs : Saturation A₁ A' θ)
    (hau : A' < A₂) (hav : A₂ ≤ A) (hbv : V₂ ≤ V)
    (n : ℕ) (a c : ℝ) (hv : |v| < V₂) :
    ‖phasePartial (frozenForce p R θ n) ((a,0),par c (flat v))‖ ≤ L := by
  have hx := (hs.size a).trans_lt hau
  have hr := h.slope (hx.le.trans hav) (hv.le.trans hbv)
  apply ContinuousLinearMap.opNorm_le_bound _ h.rate.le
  intro w
  rw [phasePartial_flat hh hL ha he.fast hs.smooth,
    (h.partials he hx hv hav hbv).1,norm_smul,Real.norm_eq_abs]
  refine mul_le_mul hr.le ?_ (norm_nonneg _) h.rate.le
  rw [Prod.norm_def,Real.norm_eq_abs,abs_mul]
  exact max_le ((mul_le_of_le_one_left (abs_nonneg _) (hs.slope a)).trans
    (norm_fst_le w)) (((norm_P_le _ _).trans (norm_Q_le w.2)).trans (norm_snd_le _))

theorem phasePartial_bound (h : JetBounds (fullSlab Y V Z) 4 M F)
    (hy : y ∈ fullSlab Y V Z) (hl : ‖phasePartial F (restPoint y)‖ ≤ L)
    (hr : L + M*max Y Z ≤ r) : ‖phasePartial F y‖ ≤ r := by
  have hd := h.derivative.diff (fullSlab_convex _ _ _) (rest_mem hy) hy
  have he : ‖phasePartial F y - phasePartial F (restPoint y)‖ ≤ M*max Y Z := by
    have hh := (fderiv ℝ F y - fderiv ℝ F (restPoint y)).opNorm_comp_le
      (ContinuousLinearMap.inl ℝ Phase D)
    rw [ContinuousLinearMap.norm_inl,mul_one] at hh
    exact hh.trans (hd.trans (mul_le_mul_of_nonneg_left (rest_dist hy) h.nn))
  exact (norm_le_norm_sub_add _ _).trans (by rw [add_comm]; exact (add_le_add hl he).trans hr)

theorem phase_difference (h : JetBounds (fullSlab Y V Z) 4 M F)
    (hr : ∀ y ∈ fullSlab Y V Z, ‖phasePartial F y‖ ≤ r)
    (hx : x ∈ slowPatch V Z) {w u : Phase}
    (hw : w ∈ fluctuationSlab Y) (hu : u ∈ fluctuationSlab Y) :
    ‖F (w,x) - F (u,x)‖ ≤ r*‖w-u‖ := by
  refine (convex_fluctuationSlab Y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun v => F (v,x)) (f' := fun v => phasePartial F (v,x))
    (fun v hv => ?_) (fun _ hv => hr _ ⟨hv,hx⟩) hu hw
  have hi : HasFDerivAt (fun w : Phase => (w,x)) (ContinuousLinearMap.inl ℝ Phase D) v :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact ((h.hasFDerivAt ⟨hv,hx⟩).comp v hi).hasFDerivWithinAt

theorem phase_high (h : JetBounds (fullSlab Y V Z) 4 M F)
    (hr : ∀ y ∈ fullSlab Y V Z, ‖phasePartial F y‖ ≤ r) (hr₀ : 0 ≤ r)
    (hf : ∀ a v c, (F ((a,0),par c (flat v))).2 = 0)
    (hx : x ∈ slowPatch V Z) (hw : w ∈ fluctuationSlab Y) :
    ‖(F (w,x)).2‖ ≤ r*Y + M*Z := by
  have h₀ : (w.1,(0:X)) ∈ fluctuationSlab Y := by
    change ‖(0:X)‖ ≤ Y; rw [norm_zero]; exact (norm_nonneg _).trans hw
  have hd := phase_difference h hr hx hw h₀
  rw [dist_flat_phase] at hd
  have he := h.diff (fullSlab_convex Y V Z)
    (x := ((w.1,0),par x.fst (flat (x.snd 0)))) (z := ((w.1,0),x)) ⟨h₀,slowPatch_rest hx⟩ ⟨h₀,hx⟩
  rw [show ((w.1,(0:X)),x) - ((w.1,0),par x.fst (flat (x.snd 0))) =
      ((0:Phase), x-par x.fst (flat (x.snd 0))) by
        exact Prod.ext (sub_self _) rfl,
    Prod.norm_def ((0:Phase),x-par x.fst (flat (x.snd 0))),norm_zero,dist_rest,max_eq_right (norm_nonneg _)] at he
  have hs := (norm_snd_le (F ((w.1,0),x) - F ((w.1,0),par x.fst (flat (x.snd 0))))).trans he
  rw [Prod.snd_sub,hf,sub_zero] at hs
  exact (norm_le_norm_sub_add _ (F ((w.1,0),x)).2).trans (add_le_add
    ((norm_snd_le (F (w,x) - F ((w.1,0),x))).trans (hd.trans (mul_le_mul_of_nonneg_left hw hr₀)))
    (hs.trans (mul_le_mul_of_nonneg_left hx.2.le h.nn)))

end FoldManifolds
