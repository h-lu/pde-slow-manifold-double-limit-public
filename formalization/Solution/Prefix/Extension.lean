module
public import Solution.Mixed.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adding increments preserves the extended evolution on its full interval
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n j : ℕ} {e τ x l u : ℝ} {Y Z F G : Path}

theorem fluc.add {x y : E} (hx : fluc n x) (hy : fluc n y) : fluc n (x+y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [WithLp.add_fst,P_add,hx.1.1,hy.1.1]
  · rw [WithLp.add_snd,P_add,hx.1.2,hy.1.2]
  · change bMean x + bMean y = 0
    rw [hx.2,hy.2,add_zero]

theorem extendedRhs.unique {t : ℝ} {x a b : E} (ha : extendedRhs p n e t x a)
    (hb : extendedRhs p n e t x b) : a = b := ha.eq.trans hb.eq.symm

theorem evolve_plus (hz : Extended p n e l u Z)
    (hy : Evolution p n e l u Y (G-F))
    (hG : ContinuousOn G (Icc l u))
    (hr : ∀ t ∈ Icc l u, fluc n (Y t) ∧ extendedRhs p n e t (Z t) (F t) ∧
      extendedRhs p n e t (Z t+Y t) (G t)) :
    Extended p n e l u (Z+Y) := by
  obtain ⟨B,hb,hz⟩ := hz
  have hm (t : ℝ) (ht : t ∈ Icc l u) := (hz _ ht).1.add (hr _ ht).1
  refine ⟨G,evolution_of_ode hy.1 (hb.2.1.add hy.2.1) hG (fun _ ht => (hm _ ht).1) ?_,
    fun _ ht => ⟨hm _ ht,(hr _ ht).2.2⟩⟩
  intro t ht j
  have he := (hz t (Ioo_subset_Icc_self ht)).2.unique (hr t (Ioo_subset_Icc_self ht)).2.1
  obtain ⟨h₁,h₂⟩ := hb.ode ht j
  obtain ⟨h₃,h₄⟩ := hy.ode ht j
  rw [he] at h₁ h₂
  constructor
  · convert h₁.fun_add h₃ using 1
    · rfl
    simp only [Pi.add_apply,Pi.sub_apply,WithLp.add_fst,fast_sub,lp.coeFn_add,lp.coeFn_sub]
    ring
  · convert h₂.fun_add h₄ using 1
    · rfl
    simp only [Pi.add_apply,Pi.sub_apply,WithLp.add_snd,slow_sub,lp.coeFn_add,lp.coeFn_sub]
    ring

theorem Mixed.extend (h : Mixed p n e τ j x Z Y)
    (hz : Extended p n e (past p e) (last p e) Z) :
    Extended p n e (past p e) (last p e) (Z+Y) := by
  obtain ⟨_,_,_,_,_,hG,hy,hr⟩ := h
  exact evolve_plus hz hy hG hr

theorem Mixed.zero (h : Mixed p n e τ j 0 Z Y) :
    Mixed p n e τ j 0 Z 0 := by
  obtain ⟨_,_,F,G,hF,_,hy,hr⟩ := h
  refine ⟨rfl,fun _ _ => ⟨rfl,fun _ _ => rfl⟩,F,F,hF,hF,?_,fun t ht => ?_⟩
  · rw [sub_self]
    refine ⟨hy.1,continuousOn_const,continuousOn_const,fun t _ => ⟨P_zero _,P_zero _⟩,fun j =>
      ⟨fun t _ => ?_,fun t _ => ?_⟩⟩ <;> simp
  · simp only [Pi.zero_apply,add_zero]
    exact ⟨⟨⟨P_zero _,P_zero _⟩,rfl⟩,(hr _ ht).2.1,(hr _ ht).2.1⟩


end FoldManifolds
