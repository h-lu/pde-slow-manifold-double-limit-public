module
public import Solution.Dynamics.CutDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The projected forcing with the slow mean removed
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {l n j : ℕ} {K b C e t s : ℝ} {x y H : E}

def cutForce (p : Data) (n : ℕ) (e t : ℝ) (x : E) : E :=
  let y := cutPoint p e t x
  pt (P n (composeX p p.R.f e y)) (e • Q (P n (composeX p p.R.g e y)))

theorem cutForce_fst (p : Data) (n : ℕ) (e t : ℝ) (x : E) :
    (cutForce p n e t x).fst = P n (composeX p p.R.f e (cutPoint p e t x)) := rfl

theorem cutForce_snd (p : Data) (n : ℕ) (e t : ℝ) (x : E) :
    (cutForce p n e t x).snd = e • Q (P n (composeX p p.R.g e (cutPoint p e t x))) := rfl

theorem Q_apply (x : X) (j : ℕ) : Q x j = if j = 0 then 0 else x j := by
  by_cases h : j = 0
  · subst j; simp [Q,P_one]
  · simp [Q,P_one,h]

theorem cutForce_fluc (p : Data) (n : ℕ) (e t : ℝ) (x : E) :
    fluc n (cutForce p n e t x) := by
  refine ⟨⟨P_idem _ _,eq_of_coords fun j => ?_⟩,?_⟩
  · by_cases h : keeps n j <;> simp [cutForce_snd,P_apply,h,Q_apply]
  · simp [bMean,cutForce_snd,Q_apply]

theorem cutForce_rhs (h : Regular p e (cutPoint p e t x)) (n : ℕ) :
    extendedRhs p n e t x (cutForce p n e t x) := by
  refine ⟨h,fun j => ?_⟩
  by_cases hj : j = 0 <;> simp [cutForce_fst,cutForce_snd,force,slow,composeX,
    P_apply,Q_apply,hj,pack_apply h.1,pack_apply h.2.1]

theorem extendedRhs.eq (h : extendedRhs p n e t x H) : H = cutForce p n e t x := by
  have hc := cutForce_rhs h.1 n
  exact pt_ext (eq_of_coords fun j => (h.2 j).1.trans (hc.2 j).1.symm)
    (eq_of_coords fun j => (h.2 j).2.trans (hc.2 j).2.symm)

theorem pt_continuous {T : Type*} [TopologicalSpace T] {f g : T → X}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => pt (f a) (g a)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.continuous.comp (hf.prodMk hg)

theorem pt_continuousOn {T : Type*} [TopologicalSpace T] {f g : T → X} {S : Set T}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun a => pt (f a) (g a)) S :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.continuous.comp_continuousOn (hf.prodMk hg)

def removeCL : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - projectionCL 1

@[simp] theorem removeCL_apply (x : X) : removeCL x = Q x := rfl

theorem cutPoint_continuous (hχ : Cutoff p.χ) (hd : 0 < p.d) (e : ℝ) :
    Continuous (fun a : ℝ × E => cutPoint p e a.1 a.2) := by
  have hc := cut_continuous hχ hd
  exact pt_continuous (hc.comp (fastCL.continuous.comp continuous_snd))
    ((flatLI.continuous.comp (continuous_const.sub (continuous_const.mul continuous_fst))).add
      (hc.comp (slowCL.continuous.comp continuous_snd)))

theorem CutDomain.force_continuous (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b) (n : ℕ) :
    ContinuousOn (fun a : ℝ × E => cutForce p n e a.1 a.2)
      (Icc (past p e) (last p e) ×ˢ univ) := by
  have hc {F : Scalar} (hf : ScalarBudget (l+1) b C F) :
      ContinuousOn (fun a : ℝ × E => P n (composeX p F e (cutPoint p e a.1 a.2)))
        (Icc (past p e) (last p e) ×ˢ univ) :=
    (projectionCL n).continuous.comp_continuousOn
      ((composeX_lipschitz h.order h.length h.alg hf h.jets e).continuousOn.comp
        (cutPoint_continuous h.cutoff h.scale e).continuousOn (fun a ha => h.mem he ha.1 a.2))
  exact pt_continuousOn (hc h.budget.scalar.1)
    ((removeCL.continuous.comp_continuousOn (hc h.budget.scalar.2)).const_smul e)


end FoldManifolds
