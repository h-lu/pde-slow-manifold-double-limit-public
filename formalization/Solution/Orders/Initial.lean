module
public import Solution.Orders.Damping
public import Solution.Cone.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform equal-time comparison on the initial slow-time band
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}

structure StripGain (p : Data) (l : ℕ) (b C D₀ c : ℝ) : Prop where
  coupled : CoupledScale (-pb p) (stripRate p l b C) c
  margin : slopeCost p l b C*D₀ ≤ velDamp p

theorem Sections.strip_gain (h : Sections p) (l : ℕ) (b C : ℝ) :
    ∃ c, ∀ᶠ D₀ in 𝓝[>] (0:ℝ), StripGain p l b C D₀ c := by
  obtain ⟨c,hc⟩ := coupledScale (neg_pos.mpr h.2.2.2.2.1)
    ((compositionLip_nonneg p b C l).trans h.strip_lip)
  exact ⟨c,(tiny_mul (slopeCost p l b C) h.damping).mono fun _ h' => ⟨hc,h'.le⟩⟩

def initialGain (p : Data) (l : ℕ) (b C c : ℝ) :=
  coupledGain c (2*p.b)*(2+2*rowLoss p l b C)+2*rowLoss p l b C

theorem StripGain.one (h : StripGain p l b C D₀ c) (hL : 0 < p.L) :
    1 ≤ initialGain p l b C c := by
  have hi : 1 ≤ rowLoss p l b C := rowLoss_one hL
  have hh := h.coupled.cpos
  refine le_add_of_nonneg_of_le ?_ (by linarith)
  exact mul_nonneg (by unfold coupledGain; positivity) (by linarith)

theorem OrderPair.initial_gain (o : OrderPair p n m l K b C e u v r a s Δ Y Z)
    (h : ForceJets p l K b C M) (h₀ : Sections p) (he : e ≤ p.b) (he' : e ≤ D₀)
    (hc : StripGain p l b C D₀ c)
    (hT : T ∈ Icc 0 u) (hT' : T ≤ v) (hT'' : e*T ≤ 2*p.b)
    (hx : ∀ t ∈ Icc 0 T, ‖Y t-flatPair (ub p) p.b‖ ≤ D₀)
    (hy : ∀ t ∈ Icc 0 T, ‖Z t-flatPair (ub p) p.b‖ ≤ D₀) :
    ‖obs p s (Y T-Z T)‖ ≤ initialGain p l b C c*Δ := by
  have hi := (o.fast hT hT').shift_rate (-pb p)
  have hw := zero_le_one.trans (rowLoss_one (l := l) (b := b) (C := C) h.length)
  have hj := mul_nonneg (mul_nonneg zero_le_two hw) o.nn
  have hg := hc.coupled.gain o.low.rate hj hi (o.slow hT hT')
    (fun j => le_add_of_nonneg_left (μ_nonneg p j))
    (fun j => mul_nonneg o.low.rate.le (μ_nonneg p j))
    (fun t ht => o.damped h h₀ he he' hc.margin (Icc_subset_Icc_right hT.2 ht)
      (Icc_subset_Icc_right hT' ht) (hx t ht) (hy t ht))
    (fun t ht => (o.slow_load h (Icc_subset_Icc_right hT.2 ht) (Icc_subset_Icc_right hT' ht)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀.strip_lip o.low.rate.le)
        (add_nonneg (by positivity) hj))) (right_mem_Icc.mpr hT.1) (by rwa [sub_zero] :
          e*(T-0) ≤ 2*p.b)
  refine (o.measured h hT ⟨hT.1,hT'⟩).trans ((add_le_add hg le_rfl).trans ?_)
  have hgain : 0 ≤ coupledGain c (2*p.b) := by have := hc.coupled.cpos; unfold coupledGain; positivity
  rw [initialGain,add_mul,mul_assoc (coupledGain _ _)]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith [o.initial.1,o.initial.2]) hgain) le_rfl

structure FlightPair (z : Corridor q) (a r D₀ ι e : ℝ) (n m : ℕ) (Y Z : Path)
    (t u t' u' s Δ : ℝ) : Prop where
  first : Flight z a r D₀ ι e n Y t u
  second : Flight z a r D₀ ι e m Z t' u'
  pair : OrderPair p n m q.l q.K q.b q.C e u u' r a s Δ Y Z

theorem FlightPair.initial (h : FlightPair z a r D₀ ι e n m Y Z t u t' u' s Δ)
    (he : e ≤ D₀) (hc : StripGain p q.l q.b q.C D₀ c) (hT : T ∈ Icc 0 (8*a/e)) :
    ‖obs p s (Y T-Z T)‖ ≤ initialGain p q.l q.b q.C c*Δ := by
  have ht := h.first.left.le.trans h.first.exit.2.le
  have hu := h.second.left.le.trans h.second.exit.2.le
  exact h.pair.initial_gain q.domain z.crossing.signs.sections h.first.small_e he hc
    (Icc_subset_Icc_right ht hT) (hT.2.trans hu) (by
      have hi := clock_on_test q.domain.entry h.first.rate
        (Icc_subset_Icc_right (ht.trans h.first.test) hT)
      unfold clock at hi; linarith [(abs_le.mp hi).1])
    (fun _ hv => h.first.first_band _ (Icc_subset_Icc_right hT.2 hv))
    (fun _ hv => h.second.first_band _ (Icc_subset_Icc_right hT.2 hv))

end FoldManifolds

