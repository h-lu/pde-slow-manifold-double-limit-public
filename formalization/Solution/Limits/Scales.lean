module
public import Solution.Spectral.Weights
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sequential detection of both small parameters
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {s e : ℝ}

theorem exponent_pos (hh : 1/2 < p.h) : 0 < exponent p := by
  have hp : 0 < p.h := by linarith
  unfold exponent βh
  split <;> positivity

theorem delay_nonneg (p : Data) (he : 0 ≤ e) : 0 ≤ delay p e := Real.rpow_nonneg he _

theorem rankRate_nonneg (p : Data) (s : ℝ) (n : ℕ) : 0 ≤ rankRate p s n :=
  Real.rpow_nonneg (by positivity) _

@[simp] theorem rankRate_top (p : Data) (n : ℕ) : rankRate p p.h n = 1 := by simp [rankRate]

theorem tendsto_delay (hh : 1/2 < p.h) :
    Tendsto (delay p) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const_nhds_zero (exponent_pos hh)

theorem tendsto_rankRate (hs : s < p.h) : Tendsto (rankRate p s) atTop (𝓝 0) := by
  simpa only [rankRate, neg_sub, Function.comp_def] using!
    (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem total_scale_iff (hh : 1/2 < p.h) (hs : s ≤ p.h) {E₀ : ℕ → ℝ} {N : ℕ → ℕ}
    (he : ∀ j, 0 < E₀ j) (hn : ∀ j, 0 < N j) :
    Tendsto (fun j => delay p (E₀ j) + rankRate p s (N j)) atTop (𝓝 0) ↔
      s < p.h ∧ Tendsto E₀ atTop (𝓝[>] 0) ∧ Tendsto N atTop atTop := by
  constructor
  · intro h
    have h₁ : Tendsto (fun j => delay p (E₀ j)) atTop (𝓝 0) := squeeze_zero'
      (Eventually.of_forall fun j => delay_nonneg _ (he j).le)
      (Eventually.of_forall fun j => le_add_of_nonneg_right (rankRate_nonneg p s (N j))) h
    have h₂ : Tendsto (fun j => rankRate p s (N j)) atTop (𝓝 0) := squeeze_zero'
      (Eventually.of_forall fun j => rankRate_nonneg _ _ _)
      (Eventually.of_forall fun j => le_add_of_nonneg_left (delay_nonneg _ (he j).le)) h
    have hlt : s < p.h := hs.lt_of_ne (fun heq => by
      rw [heq] at h₂
      simp only [rankRate_top] at h₂
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h₂))
    refine ⟨hlt,tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall he⟩,?_⟩
    · refine (h₁.rpow_const_nhds_zero (inv_pos.mpr (exponent_pos hh))).congr fun j => ?_
      rw [delay, ← Real.rpow_mul (he j).le, mul_inv_cancel₀ (exponent_pos hh).ne', Real.rpow_one]
    · have h' : Tendsto (fun j => rankRate p s (N j)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨h₂,Eventually.of_forall fun j =>
          Real.rpow_pos_of_pos (by exact_mod_cast hn j) _⟩
      apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
      refine ((tendsto_rpow_neg_nhdsGT_zero (inv_lt_zero.mpr (sub_neg.mpr hlt))).comp h').congr ?_
      intro j
      simp only [Function.comp_apply,rankRate]
      rw [← Real.rpow_mul (by positivity),mul_inv_cancel₀ (sub_neg.mpr hlt).ne,Real.rpow_one]
  · rintro ⟨hlt,h₁,h₂⟩
    simpa using ((tendsto_delay hh).comp h₁).add ((tendsto_rankRate hlt).comp h₂)

theorem sharp_tends {α : Type*} {l : Filter α} {x r : α → ℝ} {c C : ℝ}
    (hc : 0 < c) (hr : ∀ᶠ a in l, 0 ≤ r a) (hs : ∀ᶠ a in l, Sharp c C (x a) (r a)) :
    Tendsto x l (𝓝 0) ↔ Tendsto r l (𝓝 0) := by
  constructor
  · intro h
    refine squeeze_zero' hr ?_ (show Tendsto (fun a => x a / c) l (𝓝 0) by simpa using h.div_const c)
    filter_upwards [hs] with a ha
    exact (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact ha.1)
  · intro h
    refine squeeze_zero' ?_ (hs.mono fun _ ha => ha.2)
      (show Tendsto (fun a => C*r a) l (𝓝 0) by simpa using h.const_mul C)
    exact (hr.and hs).mono fun _ ha => (mul_nonneg hc.le ha.1).trans ha.2.1

theorem Rates.vanishing {S : Family} (hh : 1/2 < p.h) (hs : s ≤ p.h)
    (h : Rates p S s) : Vanishing p S s := by
  obtain ⟨c,hc,C,_,h'⟩ := h
  intro i E₀ N hN
  refine Iff.trans (sharp_tends (c := c) (C := C) hc ?_ ?_)
    (total_scale_iff hh hs (fun j => (hN j).1.1) (fun j => (hN j).2))
  · exact Eventually.of_forall fun j =>
      add_nonneg (delay_nonneg _ (hN j).1.1.le) (rankRate_nonneg _ _ _)
  · exact Eventually.of_forall fun j => ((h' _ (hN j).1 i).1 _ (hN j).2).2

theorem Rates.fixed_parameter {S : Family} (hs : s < p.h) (h : Rates p S s)
    (he : e ∈ Ioc 0 S.ε₀) (i : Comparison) :
    Tendsto (fun n => rankError p S s e n i) atTop (𝓝 0) := by
  obtain ⟨c,hc,C,_,h'⟩ := h
  refine (sharp_tends (c := c) (C := C) hc
    (Eventually.of_forall (rankRate_nonneg p s)) ?_).mpr (tendsto_rankRate hs)
  exact (eventually_gt_atTop 0).mono fun _ hn => ((h' _ he i).1 _ hn).1

theorem small_parameters {b : ℝ} (hb : 0 < b) : ∀ᶠ e in 𝓝[>] 0, e ∈ Ioc 0 b :=
  (Ioc_mem_nhdsGT hb)

theorem Rates.pde_limit {S : Family} (hh : 1/2 < p.h) (hS : 0 < S.ε₀)
    (hs : s < p.h) (h : Rates p S s) (i : Comparison) :
    Tendsto (fun e => totalError p S s e pde i) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c,hc,C,_,h'⟩ := h
  refine (sharp_tends (c := c) (C := C) hc ?_ ?_).mpr (tendsto_delay hh)
  · exact (small_parameters hS).mono fun _ he => delay_nonneg _ he.1.le
  · filter_upwards [small_parameters hS] with e he
    simpa [hs.ne] using (h' _ he i).2

theorem Rates.joint_limit {S : Family} (hh : 1/2 < p.h) (hS : 0 < S.ε₀)
    (hs : s < p.h) (h : Rates p S s) (i : Comparison) :
    Tendsto (fun z : ℝ × ℕ => totalError p S s z.1 z.2 i)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 0) := by
  obtain ⟨c,hc,C,_,h'⟩ := h
  have hp : ∀ᶠ z in (𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℕ), z.1 ∈ Ioc 0 S.ε₀ ∧ 0 < z.2 :=
    ((tendsto_fst.eventually (small_parameters hS)).and
      (tendsto_snd.eventually (eventually_gt_atTop 0)))
  apply (sharp_tends (r := fun z : ℝ × ℕ => delay p z.1 + rankRate p s z.2) (C := C) hc
    (hp.mono fun _ hz => add_nonneg (delay_nonneg _ hz.1.1.le) (rankRate_nonneg _ _ _))
    (hp.mono fun _ hz => ((h' _ hz.1 i).1 _ hz.2).2)).mpr
  simpa using ((tendsto_delay hh).comp (tendsto_fst (g := (atTop : Filter ℕ)))).add
    ((tendsto_rankRate hs).comp tendsto_snd)

end FoldManifolds

