module
public import Solution.Dynamics.Time
public import Solution.Window.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Restoring the uncut slow mean and the original equations
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n : ℕ} {e l u t : ℝ} {Y H : Path} {y : E}

def meanPath (p : Data) (e : ℝ) : Path := fun t => pt 0 (flat (clock p e t))

theorem meanPath_continuous (p : Data) (e : ℝ) : Continuous (meanPath p e) :=
  ptSlow.continuous.comp (flatLI.continuous.comp (continuous_const.sub
    (continuous_const.mul continuous_id')))

theorem cutPoint_restore (hχ : Cutoff p.χ) (hd : 0 < p.d)
    (hy : ‖y.fst‖ ≤ p.d) (hz : ‖Q y.snd‖ ≤ p.d) (hb : bMean y = clock p e t) :
    cutPoint p e t (y - meanPath p e t) = y := by
  have he : (y - meanPath p e t).snd = Q y.snd := by
    change y.snd - flat (clock p e t) = _
    rw [Q,P_one,← hb]; rfl
  have hf : (y - meanPath p e t).fst = y.fst := sub_zero _
  rw [cutPoint,he,hf,cut_inside p hχ hd hy,cut_inside p hχ hd hz,← hb]
  exact pt_ext rfl (by simp [Q,P_one,bMean])

theorem extendedRhs.restore (h : extendedRhs p n e t (y-meanPath p e t) (H t))
    (hχ : Cutoff p.χ) (hd : 0 < p.d)
    (hy : ‖y.fst‖ ≤ p.d) (hz : ‖Q y.snd‖ ≤ p.d) (hb : bMean y = clock p e t) :
    source p n e y (H t + pt 0 (flat (-e))) := by
  unfold extendedRhs at h
  dsimp only at h
  rw [cutPoint_restore hχ hd hy hz hb] at h
  refine ⟨h.1, fun j => ?_⟩
  obtain ⟨ha,hb'⟩ := h.2 j
  simp only [WithLp.add_fst,WithLp.add_snd,pt_fst,pt_snd,add_zero,lp.coeFn_add,
    Pi.add_apply,flat_apply,ha,hb']
  by_cases hj : j = 0 <;> simp [hj,slow]

theorem Evolution.restore (h : Evolution p n e l u (Y - meanPath p e) H) :
    Evolution p n e l u Y (fun t => H t + pt 0 (flat (-e))) := by
  have hc := h.2.1.add (meanPath_continuous p e).continuousOn
  rw [sub_add_cancel] at hc
  refine evolution_of_ode h.1 hc (h.2.2.1.add continuousOn_const) ?_ ?_
  · intro t ht
    obtain ⟨ha,hb⟩ := h.2.2.2.1 _ ht
    simp only [Pi.sub_apply,meanPath,WithLp.sub_fst,WithLp.sub_snd,pt_fst,pt_snd,
      sub_zero,P_sub,P_flat,sub_left_inj] at ha hb
    exact ⟨ha,hb⟩
  intro t ht j
  obtain ⟨ha,hb⟩ := h.ode ht j
  simp only [Pi.sub_apply,meanPath,WithLp.sub_fst,WithLp.sub_snd,pt_fst,pt_snd,sub_zero,
    lp.coeFn_sub,Pi.sub_apply,flat_apply] at ha hb
  simp only [WithLp.add_fst,WithLp.add_snd,pt_fst,pt_snd,add_zero,lp.coeFn_add,Pi.add_apply,
    flat_apply]
  refine ⟨ha,?_⟩
  by_cases hj : j = 0
  · subst j
    have hd : HasDerivAt (clock p e) (-e) t := by
      simpa using! ((hasDerivAt_id' t).const_mul e).const_sub p.b
    simpa [μ] using hb.fun_add hd
  · simpa [hj] using hb

theorem Extended.restore (h : Extended p n e l u (Y - meanPath p e))
    (hχ : Cutoff p.χ) (hd : 0 < p.d)
    (hy : ∀ t ∈ Icc l u, ‖(Y t).fst‖ ≤ p.d ∧ ‖Q (Y t).snd‖ ≤ p.d) :
    Mild p n e l u Y := by
  obtain ⟨H,hH,h'⟩ := h
  refine ⟨_,hH.restore,?_⟩
  intro t ht
  obtain ⟨⟨_,h₀⟩,hs⟩ := h' t ht
  have hb : bMean (Y t) = clock p e t := by
    change ((Y t).snd - flat (clock p e t)) 0 = 0 at h₀
    simpa [bMean,sub_eq_zero] using h₀
  exact extendedRhs.restore (H := H) hs hχ hd (hy _ ht).1 (hy _ ht).2 hb

theorem Extended.restrict (h : Extended p n e l u Y) {a b : ℝ}
    (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ u) : Extended p n e a b Y := by
  obtain ⟨H,hH,h'⟩ := h
  exact ⟨H,hH.restrict ha hab hb,fun _ ht => h' _ (Icc_subset_Icc ha hb ht)⟩

theorem Propagates.stop {x : D} {m : Frame} (h : Propagates p n e m x)
    (hh : 1/2 < p.h) (hL : 0 < p.L) (he : 0 ≤ e) (hχ : Cutoff p.χ) (hd : 0 < p.d)
    (hu : u ≤ horizon p e) (hf : First (aMean ∘ orbit m x) x.fst u p.ρ)
    (hy : ∀ t ∈ Icc x.fst u, ‖(orbit m x t).fst‖ ≤ p.d ∧ ‖Q (orbit m x t).snd‖ ≤ p.d) :
    Stop p n e x.fst u (orbit m x) := by
  have ht : Extended p n e x.fst u (orbit m x - meanPath p e) :=
    h.2.2.2.restrict le_rfl hf.1 hu
  exact (ht.restore hχ hd hy).stop hh hL he hf


end FoldManifolds
