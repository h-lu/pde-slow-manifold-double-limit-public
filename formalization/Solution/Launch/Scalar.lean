module
public import Solution.Launch.Bare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact scalar solutions inside the support of the cutoff
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

theorem ScalarOrbit.in_launch (hA : ScalarOrbit p e τ u A)
    (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (ht : past p e ≤ τ) (hu : u ∈ Icc τ (last p e)) (ha : ∀ t ∈ Icc τ u, |A t| ≤ p.d) (n : ℕ) :
    Extended p n e τ u (scalarLift A) := by
  have hI : Icc τ u ⊆ stepInterval p e := Icc_subset_Icc ht hu.2
  have hc : ContinuousOn (scalarLift A) (Icc τ u) :=
    ptFast.continuous.comp_continuousOn (flatLI.continuous.comp_continuousOn hA.continuous)
  have hf : ContinuousOn (evalForce p n e (scalarLift A)) (Icc τ u) :=
    (h.force_continuous he n).comp (f := fun t => (t,scalarLift A t))
      (continuousOn_id.prodMk hc) fun _ ht => ⟨hI ht,trivial⟩
  have hr (t : ℝ) : fluc n (scalarLift A t) := ⟨⟨P_flat _ _,P_zero _⟩,rfl⟩
  refine ⟨_,evolution_of_ode hu.1 hc hf (fun t _ => (hr t).1) ?_,
    fun t ht => ⟨hr t,cutForce_rhs (h.regular he (hI ht) _) _⟩⟩
  intro t ht j
  have ht' := Ioo_subset_Icc_self ht
  have h₀ := h.cut_constant he (hI ht') (ha _ ht') n
  simp only [evalForce,scalarLift,h₀,pt_fst,pt_snd,flat_apply,lp.coeFn_zero,Pi.zero_apply,
    mul_zero,add_zero]
  refine ⟨?_,hasDerivAt_const _ _⟩
  by_cases hj : j = 0
  · simpa only [hj,μ_zero,neg_zero,zero_mul,zero_add,↓reduceIte] using hA t ht'
  · simp only [hj,↓reduceIte,mul_zero,add_zero]
    exact hasDerivAt_const _ _



theorem LaunchTime.flat (d : LaunchTime p e τ) (h : ForceJets p l K b C M)
    (hg : EntranceData p n k) (hr : 0 < p.r)
    (hA : ScalarOrbit p e τ u A) (hu : u ∈ launchSpan p e τ)
    (ha : ∀ t ∈ Icc τ u, |A t| ≤ p.d) :
    EqOn (bare p n e τ (A τ) k 0) (scalarLift A) (Icc τ u) := by
  obtain ⟨hy,hi⟩ := d.solution h hg (A τ) (w := 0) (by rw [norm_zero]; positivity)
  refine Extended.unique h.order h.length h.cutoff h.scale d.small.1.le
    (hi.restrict le_rfl hu.1 hu.2) (hA.in_launch h.toCutDomain d.small d.start.1 hu ha n) ?_
  rw [hy,plainSeed_zero hg]; rfl

end FoldManifolds

