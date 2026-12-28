module
public import Solution.Reduced.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit construction of delayed paths by causal iteration
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {x : X} {u t δ M : ℝ} {F : ℝ × X → X}

def lag (δ t : ℝ) := max 0 (t-δ)
def heldLoad (δ : ℝ) (F : ℝ × X → X) (v : ℝ → X) : Path :=
  fun t => pt (F (t,v (lag δ t))) 0

def delayStep (p : Data) (x : X) (δ : ℝ) (F : ℝ × X → X) (v : ℝ → X) (t : ℝ) : X :=
  (duhamel p 0 0 (pt x 0) (heldLoad δ F v) t).fst

theorem delayStep_zero (p : Data) (x : X) (δ : ℝ) (F : ℝ × X → X) (v : ℝ → X) :
    delayStep p x δ F v 0 = x := by rw [delayStep,duhamel_initial]; rfl

theorem lag_mem (hδ : 0 ≤ δ) (ht : t ∈ Icc 0 u) : lag δ t ∈ Icc 0 u :=
  ⟨le_max_left _ _,max_le (ht.1.trans ht.2) ((sub_le_self _ hδ).trans ht.2)⟩

theorem heldLoad_cont (δ : ℝ) (hf : Continuous F) {v : ℝ → X} (hv : Continuous v) :
    Continuous (heldLoad δ F v) :=
  pt_continuous (hf.comp (continuous_id'.prodMk (hv.comp
    (show Continuous (lag δ) by unfold lag; fun_prop)))) continuous_const

theorem delayStep_cont (p : Data) (x : X) (δ : ℝ) (hf : Continuous F)
    {v : ℝ → X} (hv : Continuous v) : Continuous (delayStep p x δ F v) :=
  fastCL.continuous.comp (duhamel_continuous _ _ _ _ (heldLoad_cont _ hf hv))

theorem delayStep_causal (p : Data) (x : X) (F : ℝ × X → X) (hu : 0 ≤ u)
    {v w : ℝ → X} (he : EqOn v w (Icc 0 u)) :
    EqOn (delayStep p x δ F v) (delayStep p x δ F w) (Icc 0 (u+δ)) := by
  intro t ht
  have hh : EqOn (fun r => heatPair p 0 (t-r) (heldLoad δ F v r))
      (fun r => heatPair p 0 (t-r) (heldLoad δ F w r)) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    intro r hr
    have hs : lag δ r ∈ Icc 0 u :=
      ⟨le_max_left _ _,max_le hu (sub_le_iff_le_add.mpr (hr.2.trans ht.2))⟩
    dsimp only [heldLoad]
    rw [he hs]
  rw [delayStep,delayStep,duhamel,duhamel,intervalIntegral.integral_congr hh]

theorem delayed_fixed (p : Data) (x : X) (hf : Continuous F) (hδ : 0 < δ) (u : ℝ) :
    ∃ v : ℝ → X, Continuous v ∧ v 0 = x ∧ EqOn v (delayStep p x δ F v) (Icc 0 u) := by
  have hi (n : ℕ) : ∃ v : ℝ → X, Continuous v ∧ v 0 = x ∧
      EqOn v (delayStep p x δ F v) (Icc 0 (n*δ)) := by
    induction n with
    | zero =>
      refine ⟨fun _ => x,continuous_const,rfl,fun t ht => ?_⟩
      simp only [Nat.cast_zero,zero_mul,Icc_self,mem_singleton_iff] at ht
      rw [ht,delayStep_zero]
    | succ n ih =>
      obtain ⟨v,hv,_,he⟩ := ih
      refine ⟨_,delayStep_cont p x δ hf hv,delayStep_zero _ _ _ _ _,?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      exact delayStep_causal p x F (by positivity) he
  obtain ⟨n,hn⟩ := exists_nat_gt (u/δ)
  obtain ⟨v,hv,hx,he⟩ := hi n
  exact ⟨v,hv,hx,he.mono (Icc_subset_Icc_right ((div_lt_iff₀ hδ).mp hn).le)⟩

structure BoundedLoad (F : ℝ × X → X) (M u : ℝ) : Prop where
  cont : Continuous F
  bound : ∀ t ∈ Icc 0 u, ∀ x, ‖F (t,x)‖ ≤ M
  mean : ∀ t ∈ Icc 0 u, ∀ x, F (t,x) 0 = 0

theorem BoundedLoad.delay (h : BoundedLoad F M u) (p : Data) (x : X) (hδ : 0 < δ) :
    ∃ v, HeatPath p x M u v (fun r => F (r,v (lag δ r))) := by
  obtain ⟨v,hv,hx,he⟩ := delayed_fixed p x h.cont hδ u
  have hf := heldLoad_cont δ h.cont hv
  refine ⟨v,hx,hv.continuousOn,(fastCL.continuous.comp hf).continuousOn,
    fun t ht => h.bound _ ht _,fun t ht => h.mean _ ht _,fun j t ht => ?_⟩
  have hh := duhamel_fast p 0 0 u (pt x 0) hf j t ht
  dsimp only at hh ⊢
  rw [duhamel_initial] at hh
  rw [he ht,hx]
  exact hh


end FoldManifolds
