module
public import Solution.Dynamics.Gronwall
public import Solution.Dynamics.Forces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full Hilbert energy inequalities without a domain assumption on the initial data
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n : ℕ} {e l u s t k : ℝ} {Y F Z H : Path}

def fastRow (j : ℕ) : E →L[ℝ] ℝ := coeffCL j ∘L fastCL
def slowRow (j : ℕ) : E →L[ℝ] ℝ := coeffCL j ∘L slowCL

theorem Evolution.difference (h : Evolution p n e l u Y F) (h' : Evolution p n e l u Z H) :
    Evolution p n e l u (Y-Z) (F-H) := by
  refine ⟨h.1,h.2.1.sub h'.2.1,h.2.2.1.sub h'.2.2.1,?_,?_⟩
  · intro r hr
    obtain ⟨hy,hz⟩ := h.2.2.2.1 r hr
    obtain ⟨hy',hz'⟩ := h'.2.2.2.1 r hr
    simp [retained,Pi.sub_apply,WithLp.sub_fst,WithLp.sub_snd,P_sub,hy,hz,hy',hz']
  · intro j
    have hf := (fastRow j).continuous
    have hs := (slowRow j).continuous
    exact ⟨(h.2.2.2.2 j).1.difference (h'.2.2.2.2 j).1 (hf.comp_continuousOn h.2.1)
      (hf.comp_continuousOn h.2.2.1) (hf.comp_continuousOn h'.2.1)
      (hf.comp_continuousOn h'.2.2.1),
      (h.2.2.2.2 j).2.difference (h'.2.2.2.2 j).2 (hs.comp_continuousOn h.2.1)
      (hs.comp_continuousOn h.2.2.1) (hs.comp_continuousOn h'.2.1)
      (hs.comp_continuousOn h'.2.2.1)⟩

theorem Heat.scale {x f : ℝ → ℝ} (h : Heat k l u x f) (a : ℝ) :
    Heat k l u (fun t => a*x t) (fun t => a*f t) := by
  rw [heat_formula_iff] at h ⊢
  intro t ht
  rw [h t ht]
  simp_rw [mul_left_comm (Real.exp (k*_)) a, intervalIntegral.integral_const_mul]
  ring

theorem Evolution.observed (h : Evolution p n e l u Y F) (hs : s ≤ p.h) :
    Evolution p n e l u (obs p s ∘ Y) (obs p s ∘ F) := by
  have hc := (obs_lipschitz p hs).continuous
  refine ⟨h.1,hc.comp_continuousOn h.2.1,hc.comp_continuousOn h.2.2.1,?_,?_⟩
  · intro r hr
    obtain ⟨hy,hz⟩ := h.2.2.2.1 r hr
    simp [retained,Function.comp_apply,obs,pt_fst,pt_snd,← lower_P p hs,hy,hz]
  · intro j
    simp only [Function.comp_apply,obs,pt_fst,pt_snd,lower_coord p hs]
    exact ⟨(h.2.2.2.2 j).1.scale _,(h.2.2.2.2 j).2.scale _⟩

def rowEnergy (j : ℕ) (y : E) : ℝ := (y.fst j)^2 + (y.snd j)^2

theorem hasSum_energy (y : E) : HasSum (fun j => rowEnergy j y) (‖y‖^2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact (hasSum_sq y.fst).add (hasSum_sq y.snd)

theorem rowEnergy_nonneg (j : ℕ) (y : E) : 0 ≤ rowEnergy j y :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem rowEnergy_continuous (j : ℕ) : Continuous (rowEnergy j) :=
  ((fastRow j).continuous.fun_pow 2).add ((slowRow j).continuous.fun_pow 2)

theorem Evolution.row_energy (h : Evolution p n e l u Y F) (he : 0 ≤ e)
    (ht : t ∈ Ioo l u) (j : ℕ) :
    ∃ d ≤ rowEnergy j (Y t) + rowEnergy j (F t), HasDerivAt (rowEnergy j ∘ Y) d t := by
  obtain ⟨a,ha,da⟩ := (h.2.2.2.2 j).1.energy (μ_nonneg p j)
    ((fastRow j).continuous.comp_continuousOn h.2.2.1) ht
  obtain ⟨b,hb,db⟩ := (h.2.2.2.2 j).2.energy (mul_nonneg he (μ_nonneg p j))
    ((slowRow j).continuous.comp_continuousOn h.2.2.1) ht
  exact ⟨a+b,by unfold rowEnergy; linarith,da.fun_add db⟩

theorem partial_energy_le (y : E) (N : ℕ) :
    ∑ j ∈ Finset.range N, rowEnergy j y ≤ ‖y‖^2 := by
  rw [← (hasSum_energy y).tsum_eq]
  exact (hasSum_energy y).summable.sum_le_tsum _ fun j _ => rowEnergy_nonneg j y

theorem Evolution.energy (h : Evolution p n e l u Y F) (he : 0 ≤ e)
    {g : ℝ → ℝ} (hc : ContinuousOn g (Icc l u))
    (hg : ∀ t ∈ Icc l u, ‖Y t‖^2 + ‖F t‖^2 ≤ g t) (ht : t ∈ Icc l u) :
    ‖Y t‖^2 ≤ ‖Y l‖^2 + ∫ r in l..t, g r := by
  apply le_of_tendsto ((hasSum_energy (Y t)).tendsto_sum_nat)
  refine Eventually.of_forall fun N => ?_
  have hN := continuousOn_finsetSum (f := fun j => rowEnergy j ∘ Y) (Finset.range N)
    fun j _ => (rowEnergy_continuous j).comp_continuousOn h.2.1
  refine (le_integral_of_deriv hN hc ?_ ht).trans
    (add_le_add (partial_energy_le (Y l) N) le_rfl)
  intro r hr
  choose d hd dd using h.row_energy he hr
  refine ⟨_,?_,HasDerivAt.fun_sum (A := fun j => rowEnergy j ∘ Y) fun j _ => dd j⟩
  apply (Finset.sum_le_sum (s := Finset.range N) (fun i _ => hd i)).trans
  rw [Finset.sum_add_distrib]
  exact (add_le_add (partial_energy_le _ N) (partial_energy_le _ N)).trans
    (hg r (Ioo_subset_Icc_self hr))

theorem Evolution.growth (h : Evolution p n e l u Y F) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hf : ∀ r ∈ Icc l u, ‖F r‖^2 ≤ k * ‖Y r‖^2) (ht : t ∈ Icc l u) :
    ‖Y t‖^2 ≤ Real.exp ((1+k)*(t-l))*‖Y l‖^2 := by
  have hc := h.2.1.norm.fun_pow 2
  refine gronwall_integral (by positivity) hc (fun s hs =>
    h.energy he (hc.const_mul _) (fun r hr => ?_) hs) ht
  linarith [hf r hr]


end FoldManifolds
