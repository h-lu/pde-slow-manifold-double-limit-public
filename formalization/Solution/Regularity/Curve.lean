module
public import Solution.Regularity.FastVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong time derivatives along the physical trajectory
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}

theorem TimeCurve.add {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {f g u v : ℝ → B}
    {s t : ℝ} (h : TimeCurve s t f u) (h' : TimeCurve s t g v) :
    TimeCurve s t (f+g) (u+v) :=
  ⟨h.value.add h'.value,h.speed.add h'.speed,fun _ ht => (h.derive _ ht).add (h'.derive _ ht)⟩

theorem TimeCurve.restrict {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {f g : ℝ → B}
    (h : TimeCurve τ u f g) (hs : τ ≤ s) (ht : t ≤ u) : TimeCurve s t f g :=
  ⟨h.value.mono (Icc_subset_Icc hs ht),h.speed.mono (Icc_subset_Icc hs ht),
    fun _ hi => h.derive _ (Ioo_subset_Ioo hs ht hi)⟩

theorem TimeCurve.pair {v w : ℝ → X} (h : TimeCurve τ u f g) (h' : TimeCurve τ u v w) :
    TimeCurve τ u (fun t => pt (f t) (v t)) (fun t => pt (g t) (w t)) := by
  have he (f v : ℝ → X) : ptFast ∘ f + ptSlow ∘ v = fun t => pt (f t) (v t) := by
    funext t
    change pt (f t) 0 + pt 0 (v t) = _
    rw [pt_add,zero_add,add_zero]
  rw [← he,← he]
  exact (h.map ptFast).add (h'.map ptSlow)

def slowVelocity (p : Data) (n : ℕ) (e η : ℝ) (Y : Path) (t : ℝ) :=
  flat (-η) + waveVelocity p n e η Y t

def fullSpeed (p : Data) (n : ℕ) (e : ℝ) (Y : Path) (t : ℝ) :=
  pt (fastVelocity p n e Y t) (slowVelocity p n e e Y t)

theorem AgedDriver.slow_curve (m : AgedDriver p n l K b C e η u r a Y)
    (h : ForceJets p l K b C M) (hu : 2*a/η ≤ u)
    (hc : ∀ t ∈ Icc 0 u, bMean (Y t) = clock p η t) :
    TimeCurve (2*a/η) u (slowPath Y) (slowVelocity p n e η Y) := by
  have hi : 0 ≤ 2*a/η := div_nonneg (by linarith [m.age]) m.rate.le
  obtain ⟨hv,hw⟩ := m.velocity h hu
  have hq : TimeCurve (2*a/η) u (wavePath Y) (waveVelocity p n e η Y) :=
    ⟨hv.cont,hw,fun _ ht => hv.derivative ht⟩
  have hb : TimeCurve (2*a/η) u (clock p η) (fun _ => -η) :=
    ⟨by unfold clock; fun_prop,continuousOn_const,fun t _ => by
      simpa using! ((hasDerivAt_id' t).const_mul η).const_sub p.b⟩
  refine ((hb.map flatLI.toContinuousLinearMap).add hq).of_eq ?_
  intro t ht
  change (Y t).snd = flat (clock p η t)+Q (Y t).snd
  rw [← hc t (Icc_subset_Icc_left hi ht),Q,P_one,bMean,add_sub_cancel]

theorem MovingFields.curve (m : MovingFields p n l K b C e u r a Y)
    (h : ForceJets p l K b C M) (hu : 2*a/e ≤ u) :
    TimeCurve (2*a/e) u Y (fullSpeed p n e Y) :=
  ((m.fast_curve h hu).1.pair (m.slow_curve h hu m.clock)).of_eq (fun _ _ => rfl)

theorem MovingFields.slow_size (m : MovingFields p n l K b C e u r a Y)
    (h : ForceJets p l K b C M) (ht : t ∈ Ioo (2*a/e) u) :
    ‖(fullSpeed p n e Y t).snd-flat (-e)‖ ≤ e*speedBound p l b C a r := by
  rw [fullSpeed,pt_snd,slowVelocity,add_sub_cancel_left]
  exact (m.speed h ht).2

end FoldManifolds
