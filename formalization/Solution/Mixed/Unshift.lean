module
public import Solution.Mixed.Laws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conversion between the shifted integral equations and the frozen mixed problem
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {j n : ℕ} {e τ x t : ℝ} {F Y Z : Path}

theorem mixedData_tilt :
    MixedData p e τ j x (tilting p e τ j Y) ↔ MixedData p e τ j x Y := by
  have ht (s : ℝ) := (tilt_pos p e τ j s).ne'
  simp only [MixedData,tilting,tilt_self,one_smul,WithLp.smul_fst,WithLp.smul_snd,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul,mul_eq_zero,ht,false_or]

theorem shiftHeat_iff {G : Path} (hy : ContinuousOn Y (stepInterval p e))
    (hf : ContinuousOn F (stepInterval p e))
    (hg : EqOn G (tilting p e τ j F) (stepInterval p e)) :
    ShiftHeat p e j (tilting p e τ j Y) G ↔
      ∀ k, Heat (μ p k) (past p e) (last p e) (fun t => (Y t).fst k) (fun t => (F t).fst k) ∧
        Heat (e*μ p k) (past p e) (last p e) (fun t => (Y t).snd k) (fun t => (F t).snd k) := by
  have hd (k : ℕ) (T : E →L[ℝ] ℝ) (d : ℝ) :
      Heat (d-slowRate p e k) (past p e) (last p e)
        (T ∘ tilting p e τ k Y) (T ∘ tilting p e τ k F) ↔
      Heat d (past p e) (last p e) (T ∘ Y) (T ∘ F) := by
    simp only [tilting,tilt,Function.comp_def,map_smul,smul_eq_mul]
    exact weighted_heat_iff (T.continuous.comp_continuousOn hy)
      (T.continuous.comp_continuousOn hf) _ _ _
  have ht (T : E →L[ℝ] ℝ) : EqOn (T ∘ G) (T ∘ tilting p e τ j F) (stepInterval p e) :=
    fun _ h => congrArg T (hg h)
  constructor
  · intro h k
    exact ⟨(hd j (fastRow k) _).mp ((h k).1.congr (fun _ _ => rfl) (ht (fastRow k))),
      (hd j (slowRow k) _).mp ((h k).2.congr (fun _ _ => rfl) (ht (slowRow k)))⟩
  · intro h k
    exact ⟨((hd j (fastRow k) _).mpr (h k).1).congr (fun _ _ => rfl) (ht (fastRow k)).symm,
      ((hd j (slowRow k) _).mpr (h k).2).congr (fun _ _ => rfl) (ht (slowRow k)).symm⟩

theorem Mixed.data (h : Mixed p n e τ j x Z Y) : MixedData p e τ j x Y := by
  obtain ⟨hx,hb,F₁,F₂,h₁,h₂,hY,hr⟩ := h
  have hu := hY.1
  refine ⟨hx,fun k => ⟨?_,fun hk => ?_⟩⟩
  · by_cases hm : keeps n k
    · rw [edgeFast,fastGap,edge_eq]; exact (hb k hm).1
    · exact P_eq_iff.mp (hr _ (edge_mem hu _)).1.1.1 _ hm
  · by_cases hm : keeps n k
    · by_cases hk' : k = 0
      · subst k; exact (hr _ (edge_mem hu _)).1.2
      rw [edgeSlow,slowGap,edge_eq]
      exact (hb k hm).2 (Nat.pos_of_ne_zero hk') hk
    · exact P_eq_iff.mp (hr _ (edge_mem hu _)).1.1.2 _ hm

theorem Mixed.continuous (h : Mixed p n e τ j x Z Y) :
    ContinuousOn Y (stepInterval p e) := by
  obtain ⟨_,_,_,_,_,_,hY,_⟩ := h
  exact hY.2.1

theorem Mixed.fluc (h : Mixed p n e τ j x Z Y) (ht : t ∈ stepInterval p e) :
    FoldManifolds.fluc n (Y t) := by
  obtain ⟨_,_,_,_,_,_,_,hY⟩ := h
  exact (hY _ ht).1

theorem mixed_of_data {G : Path} (hd : MixedData p e τ j x Y)
    (hf : ContinuousOn F (stepInterval p e)) (hg : ContinuousOn G (stepInterval p e))
    (hy : Evolution p n e (past p e) (last p e) Y (G-F))
    (hr : ∀ t ∈ stepInterval p e, fluc n (Y t) ∧ extendedRhs p n e t (Z t) (F t) ∧
      extendedRhs p n e t (Z t+Y t) (G t)) : Mixed p n e τ j x Z Y := by
  refine ⟨hd.1,fun k _ => ?_,F,G,hf,hg,hy,hr⟩
  have h := hd.2 k
  simp only [edgeFast,edgeSlow,fastGap,slowGap,edge_eq,slowRate] at h
  exact ⟨h.1,fun _ => h.2⟩


end FoldManifolds
