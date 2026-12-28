module
public import Solution.Comparison.Column
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projecting a full prefix of increments before estimating its tail
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j k l : ℕ} {e τ t i K b C M H D a d P₀ U : ℝ}
  {Y Z Y' Z' F G : Path}

theorem Evolution.project {u s : ℝ} (h : Evolution p m e s u Y F) (n : ℕ) :
    Evolution p n e s u (restrictPair n ∘ Y) (restrictPair n ∘ F) := by
  refine ⟨h.1,(restrictPair n).continuous.comp_continuousOn h.2.1,
    (restrictPair n).continuous.comp_continuousOn h.2.2.1,fun _ _ => ⟨P_idem _ _,P_idem _ _⟩,?_⟩
  intro j
  by_cases hj : keeps n j
  · simpa only [Function.comp_apply,restrictPair_apply,pt_fst,pt_snd,P_apply,ite_eq_left hj] using
      h.2.2.2.2 j
  constructor <;> intro r _ <;> simp [restrictPair_apply,P_apply,hj]

theorem Evolution.omitted {u s : ℝ} (h : Evolution p m e s u Y F)
    (hL : 0 < p.L) (he : e ∈ Ioc 0 1) (hi : i ∈ Icc (-p.h) p.h)
    (hn : 0 < n) (hs : restrictPair n (Y s) = Y s)
    (hf : ∀ r ∈ Icc s u, ‖F r‖ ≤ U) (ht : t ∈ Icc s u) :
    ‖obs p i (restrictPair n (Y t) - Y t)‖ ≤ inverseScale p/e * (n:ℝ)^(i-p.h-2)*U := by
  have hh := (h.project n).rank_compare h hL he hi hn (le_refl (0:ℝ))
    ((norm_nonneg _).trans (hf _ ht)) hf (fun _ _ => by
      simp only [Function.comp_apply,sub_self,obs_zero hi.2,norm_zero,zero_mul,le_refl]) ht
  simpa only [Function.comp_apply,hs,sub_self,obs_zero hi.2,norm_zero,zero_add,zero_mul,
    Real.exp_zero,one_mul] using hh

theorem Mixed.retained_past (h : Mixed p m e τ j a Z Y)
    (he : e ∈ Ioc 0 1) (hj : j < n) :
    restrictPair n (Y (past p e)) = Y (past p e) := by
  apply restrictPair_of_retained
  have hs (k : ℕ) (hk : ¬keeps n k) : j < k ∧ 0 ≤ fastGap p e j k ∧ 0 ≤ slowGap p e j k := by
    have hjk := hj.trans_le (le_of_not_gt (fun hh => hk (Or.inr hh)))
    have hu := slowRate_mono p he.1.le hjk.le
    exact ⟨hjk,sub_nonneg.mpr (hu.trans (mul_le_of_le_one_left (μ_nonneg p k) he.2)),
      sub_nonneg.mpr hu⟩
  constructor <;> apply P_eq_iff.mpr <;> intro k hk
  · simpa only [edgeFast,edge,ite_eq_left (hs k hk).2.1] using (h.data.2 k).1
  · simpa only [edgeSlow,edge,ite_eq_left (hs k hk).2.2] using
      (h.data.2 k).2 (hs k hk).1.ne'

variable {v : X} {ys : ℕ → Path}

theorem Increments.partial (h : Increments p m e τ v Z ys) (hj : J p e ≤ k) (t : ℝ) :
    partialPath Z ys k t = Z t + ∑ j ∈ Finset.Ico (J p e) k, ys j t := by
  rw [partialPath,Pi.add_apply,Finset.sum_apply,Finset.sum_Ico_eq_sub _ hj]
  have h₀ : ∑ j ∈ Finset.range (J p e), ys j t = 0 := by
    apply Finset.sum_eq_zero
    intro j hj'
    have hh := h j
    rw [ite_eq_right (fun h => (Finset.mem_range.mp hj').not_ge h.1)] at hh
    rw [hh]; rfl
  rw [h₀,sub_zero]

theorem Increments.retained_past (h : Increments p m e τ v Z ys)
    (he : e ∈ Ioc 0 1) (hk : k ≤ n) :
    restrictPair n ((partialPath Z ys k-Z) (past p e)) = (partialPath Z ys k-Z) (past p e) := by
  rw [partialPath,add_sub_cancel_left,Finset.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h₀ := h j
  split at h₀
  · exact h₀.1.retained_past he ((Finset.mem_range.mp hj).trans_le hk)
  · rw [h₀,Pi.zero_apply,map_zero]

theorem Increments.collective (h : Increments p m e τ v Z ys) (hd : CutDomain p l K b C)
    (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1) (hi : i ∈ Icc (-p.h) p.h)
    (hz : Extended p m e (past p e) (last p e) Z) (hn : 0 < n) (hk : k ≤ n)
    (ht : t ∈ stepInterval p e) :
    let y := partialPath Z ys k t - Z t
    ‖obs p i (restrictPair n y - y)‖ ≤
      inverseScale p/e * (n:ℝ)^(i-p.h-2)*(2*forceBound p l b C) := by
  have hv := (h.extended hz k).evolution.difference hz.evolution
  refine hv.omitted hd.length ⟨he.1,he'⟩ hi hn (h.retained_past ⟨he.1,he'⟩ hk) (fun r hr => ?_) ht
  rw [Pi.sub_apply,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hd.norm he hr _ _) (hd.norm he hr _ _))

end FoldManifolds

