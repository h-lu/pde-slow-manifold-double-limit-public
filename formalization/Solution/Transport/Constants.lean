module
public import Solution.Transport.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The homogeneous lifted orbit solves the full cut equation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n l : ℕ} {K b C e t u a z : ℝ} {A : ℝ → ℝ}

theorem mode_flat (hh : 1/2 < p.h) (hL : 0 < p.L)
    (F : Scalar) (e a z : ℝ) (j : ℕ) :
    mode p F e (pt (flat a) (flat z)) j = flat (F (a,z,e)) j := by
  have h := (scale_of_order_length p hh hL).2.1 (flat (F (a,z,e))) j
  simpa only [mode,atField,pt_fst,pt_snd,field_flat] using h

theorem cutPoint_constant (hχ : Cutoff p.χ) (hd : 0 < p.d) (ha : |a| ≤ p.d) (e t : ℝ) :
    cutPoint p e t (pt (flat a) 0) = pt (flat a) (flat (clock p e t)) := by
  simp only [cutPoint,pt_fst,pt_snd,cut_inside p hχ hd (show ‖flat a‖ ≤ p.d by rwa [norm_flat]),
    cut_inside p hχ hd (show ‖(0:X)‖ ≤ p.d by rw [norm_zero]; exact hd.le),add_zero]

theorem CutDomain.cut_constant (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (ht : t ∈ stepInterval p e) (ha : |a| ≤ p.d) (n : ℕ) :
    cutForce p n e t (pt (flat a) 0) = pt (flat (p.R.f (a,clock p e t,e))) 0 := by
  have hr := (cutForce_rhs (h.regular he ht (pt (flat a) 0)) n).2
  have h₀ : keeps n 0 := by unfold keeps pde; omega
  apply pt_ext <;> apply eq_of_coords <;> intro j
  · rw [(hr j).1,cutPoint_constant h.cutoff h.scale ha,force,mode_flat h.order h.length]
    by_cases hj : j = 0 <;> simp [hj,h₀]
  · rw [(hr j).2,cutPoint_constant h.cutoff h.scale ha,slow,mode_flat h.order h.length]
    by_cases hj : j = 0 <;> simp [hj]

def scalarLift (A : ℝ → ℝ) : Path := fun t => pt (flat (A t)) 0

theorem ScalarOrbit.extended (hA : ScalarOrbit p e (past p e) u A)
    (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hu : u ∈ stepInterval p e) (ha : ∀ t ∈ Icc (past p e) u, |A t| ≤ p.d) (n : ℕ) :
    Extended p n e (past p e) u (scalarLift A) := by
  have hI : Icc (past p e) u ⊆ stepInterval p e := Icc_subset_Icc_right hu.2
  have hc : ContinuousOn (scalarLift A) (Icc (past p e) u) :=
    ptFast.continuous.comp_continuousOn (flatLI.continuous.comp_continuousOn hA.continuous)
  have hf : ContinuousOn (evalForce p n e (scalarLift A)) (Icc (past p e) u) :=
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


end FoldManifolds
