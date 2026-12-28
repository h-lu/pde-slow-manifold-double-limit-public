module
public import Solution.Dynamics.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Restarting the true PDE and recovering the slow clock
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n : ℕ} {e l u a b t : ℝ} {Y F : Path}

theorem Evolution.ode (h : Evolution p n e l u Y F) (ht : t ∈ Ioo l u) (j : ℕ) :
    HasDerivAt (fun r => (Y r).fst j) (-μ p j * (Y t).fst j + (F t).fst j) t ∧
    HasDerivAt (fun r => (Y r).snd j) (-(e*μ p j) * (Y t).snd j + (F t).snd j) t :=
  ⟨(h.2.2.2.2 j).1.ode ((fastRow j).continuous.comp_continuousOn h.2.2.1) ht,
    (h.2.2.2.2 j).2.ode ((slowRow j).continuous.comp_continuousOn h.2.2.1) ht⟩

theorem evolution_of_ode (h : l ≤ u) (hy : ContinuousOn Y (Icc l u))
    (hf : ContinuousOn F (Icc l u)) (hr : ∀ t ∈ Icc l u, retained n (Y t))
    (hd : ∀ t ∈ Ioo l u, ∀ j,
      HasDerivAt (fun r => (Y r).fst j) (-μ p j * (Y t).fst j + (F t).fst j) t ∧
      HasDerivAt (fun r => (Y r).snd j) (-(e*μ p j) * (Y t).snd j + (F t).snd j) t) :
    Evolution p n e l u Y F :=
  ⟨h,hy,hf,hr,fun j =>
    ⟨heat_of_ode ((fastRow j).continuous.comp_continuousOn hy)
      ((fastRow j).continuous.comp_continuousOn hf) (fun _ ht => (hd _ ht j).1),
    heat_of_ode ((slowRow j).continuous.comp_continuousOn hy)
      ((slowRow j).continuous.comp_continuousOn hf) (fun _ ht => (hd _ ht j).2)⟩⟩

theorem Evolution.restrict (h : Evolution p n e l u Y F) (ha : l ≤ a) (hab : a ≤ b)
    (hb : b ≤ u) : Evolution p n e a b Y F :=
  evolution_of_ode hab (h.2.1.mono (Icc_subset_Icc ha hb)) (h.2.2.1.mono (Icc_subset_Icc ha hb))
    (fun _ ht => h.2.2.2.1 _ (Icc_subset_Icc ha hb ht))
    (fun _ ht => h.ode (Ioo_subset_Ioo ha hb ht))

theorem Mild.restrict (h : Mild p n e l u Y) (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ u) :
    Mild p n e a b Y := by
  obtain ⟨H,hH,hh⟩ := h
  exact ⟨H,hH.restrict ha hab hb,fun _ ht => hh _ (Icc_subset_Icc ha hb ht)⟩

theorem Evolution.shift (h : Evolution p n e l u Y F) (a : ℝ) :
    Evolution p n e (l-a) (u-a) (fun s => Y (s+a)) (fun s => F (s+a)) := by
  have hm : MapsTo (fun s => s+a) (Icc (l-a) (u-a)) (Icc l u) :=
    fun _ hs => ⟨sub_le_iff_le_add.mp hs.1,le_sub_iff_add_le.mp hs.2⟩
  have hc : ContinuousOn (fun s => s+a) (Icc (l-a) (u-a)) :=
    (continuous_id'.add continuous_const).continuousOn
  refine evolution_of_ode (sub_le_sub_right h.1 a) (h.2.1.comp hc hm) (h.2.2.1.comp hc hm)
    (fun _ hs => h.2.2.2.1 _ (hm hs)) ?_
  intro s hs j
  obtain ⟨hf,hg⟩ := h.ode (show s+a ∈ Ioo l u from
    ⟨sub_lt_iff_lt_add.mp hs.1,lt_sub_iff_add_lt.mp hs.2⟩) j
  have hd := (hasDerivAt_id' s).add_const a
  exact ⟨by simpa [Function.comp_def] using hf.comp s hd,
    by simpa [Function.comp_def] using hg.comp s hd⟩

theorem Mild.shift (h : Mild p n e l u Y) (a : ℝ) :
    Mild p n e (l-a) (u-a) (fun s => Y (s+a)) := by
  obtain ⟨F,hF,hf⟩ := h
  exact ⟨_,hF.shift a,fun _ hs => hf _ ⟨sub_le_iff_le_add.mp hs.1,le_sub_iff_add_le.mp hs.2⟩⟩

theorem Mild.clock_increment (h : Mild p n e l u Y) (ht : t ∈ Icc l u) :
    bMean (Y t) = bMean (Y l) - e*(t-l) := by
  obtain ⟨F,hF,hf⟩ := h
  have hi := (hF.2.2.2.2 0).2 t ht
  simp only [μ, Nat.cast_zero,zero_mul,zero_div,zero_pow (by decide : 2 ≠ 0),mul_zero,
    neg_zero, Real.exp_zero,one_mul] at hi
  have hc : (∫ s in l..t, (F s).snd 0) = ∫ _ in l..t, -e := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hs
    simpa [slow] using (hf s (Icc_subset_Icc_right ht.2 hs)).2 0 |>.2
  rw [hc,intervalIntegral.integral_const,smul_eq_mul] at hi
  unfold bMean
  linarith

theorem Mild.clock_law (h : Mild p n e 0 u Y) (h₀ : bMean (Y 0) = p.b) (ht : t ∈ Icc 0 u) :
    bMean (Y t) = clock p e t := by rw [h.clock_increment ht,h₀,sub_zero]; rfl

theorem Stop.restart (h : Stop p n e l u Y) (hh : 1/2 < p.h) (hL : 0 < p.L)
    (he : 0 ≤ e) (ht : t ∈ Icc l u) :
    Stop p n e 0 (u-t) (fun s => Y (s+t)) := by
  have hm := (h.1.1.restrict ht.1 ht.2 le_rfl).shift t
  rw [sub_self] at hm
  refine hm.stop hh hL he ⟨sub_nonneg.mpr ht.2,?_,?_⟩
  · simpa using h.2.2.1
  · exact fun s hs => h.2.2.2 _ ⟨ht.1.trans (le_add_of_nonneg_left hs.1),
      lt_sub_iff_add_lt.mp hs.2⟩


theorem invariant_of_stops {V : Set E} (hh : 1/2 < p.h) (hL : 0 < p.L) (he : 0 ≤ e)
    (h : ∀ x ∈ V, ∃ l u Y, Y l = x ∧ Stop p n e l u Y ∧ MapsTo Y (Icc l u) V) :
    Invariant p n e V := by
  intro x hx
  obtain ⟨l,u,Y,h₀,hs,hm⟩ := h x hx
  refine ⟨u-l,_,by simp [h₀],hs.restart hh hL he (left_mem_Icc.mpr hs.2.1),?_⟩
  exact fun _ ht => hm ⟨le_add_of_nonneg_left ht.1,le_sub_iff_add_le.mp ht.2⟩

theorem tube_invariant {m : Raw} (hh : 1/2 < p.h) (hL : 0 < p.L) (he : 0 ≤ e)
    (hs : ∀ w ∈ ballN n p.r, Stop p n e 0 (m.exit w) (rawPath m w)) :
    Invariant p n e (tube p n m) := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨_,_,?_,(hs x.snd hx.1).restart hh hL he hx.2,?_⟩
  · rw [zero_add]; rfl
  intro s ht
  exact ⟨par (s+x.fst) x.snd,⟨hx.1,add_nonneg ht.1 hx.2.1,le_sub_iff_add_le.mp ht.2⟩,rfl⟩


end FoldManifolds
