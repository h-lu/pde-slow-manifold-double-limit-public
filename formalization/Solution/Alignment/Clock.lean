module
public import Solution.Alignment.Match
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The heat equation under a nonuniform change of time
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
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}

theorem Diffusion.congr (h : Diffusion ν a b f g)
    (hf : EqOn f' f (Icc a b)) (hg : EqOn g' g (Icc a b)) : Diffusion ν a b f' g' := by
  refine ⟨h.order,h.cont.congr hf,h.load.congr hg,fun t ht j => ?_⟩
  rw [hf (Ioo_subset_Icc_self ht),hg (Ioo_subset_Icc_self ht)]
  refine (h.ode t ht j).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  rw [hf hs]

theorem Diffusion.time_change (h : Diffusion ν c d f g)
    (hz : TimeCurve c d f f') (ht : TimeChange a b c d φ) (hc : TimeCurve a b φ φ') :
    Diffusion ν a b (f ∘ φ) (fun t => g (φ t)+(φ' t-1) • f' (φ t)) := by
  refine ⟨ht.order,h.cont.comp ht.cont ht.maps,
    (h.load.comp ht.cont ht.maps).add
      ((hc.speed.sub continuousOn_const).smul (hz.speed.comp ht.cont ht.maps)),fun t hi j => ?_⟩
  have hx := (hz.map (coeffCL j)).derive _ (ht.inner hi)
  have hh := hx.unique (h.ode _ (ht.inner hi) j)
  convert (h.ode _ (ht.inner hi) j).comp t (hc.derive _ hi) using 1
  · rfl
  simp only [Function.comp_apply,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  change f' (φ t) j = _ at hh
  rw [hh]; ring

theorem Diffusion.with_gap (h : Diffusion (μ p) a b f g)
    (hf : ∀ t ∈ Icc a b, f t 0 = 0) : Diffusion (fun j => max (μ p 1) (μ p j)) a b f g :=
  h.change_rate fun t ht j => by
    rcases eq_or_ne j 0 with rfl|hj
    · exact .inr (hf t (Ioo_subset_Icc_self ht))
    · exact .inl (max_eq_right (μ_mono _ (by omega))).symm

def matchedSpeed (p : Data) (n m : ℕ) (e : ℝ) (Y Z : Path) (φ : ℝ → ℝ) (v : ℝ) :=
  meanSpeed p n e Y v / meanSpeed p m e Z (φ v)

def matchedLoad (p : Data) (n m : ℕ) (s e : ℝ) (Y Z : Path) (φ : ℝ → ℝ) (v : ℝ) :=
  dFastLoad p n s e Y (Z ∘ φ) v -
    (matchedSpeed p n m e Y Z φ v-1) • seen p n s (fastVelocity p m e Z (φ v))

namespace Aligned
variable (h : Aligned z a r D₀ ι e n m Y Z t u t' u' s Δ τ τ' φ)
include h

theorem main (hv : v ∈ Icc τ t) : v ∈ Icc (3*a/e) u :=
  Icc_subset_Icc h.start h.first.exit.2.le hv

theorem other (hv : v ∈ Icc τ t) : φ v ∈ Icc (3*a/e) u' :=
  Icc_subset_Icc h.start' h.second.exit.2.le (h.change.maps hv)

theorem low_time (hv : v ∈ Icc τ t) : v ∈ Icc 0 u :=
  Icc_subset_Icc_left h.first.positive_start.le (h.main hv)

theorem high_time (hv : v ∈ Icc τ t) : φ v ∈ Icc 0 u' :=
  Icc_subset_Icc_left h.second.positive_start.le (h.other hv)

theorem speed (hv : v ∈ Icc τ t) :
    dFastLoad p n s e Y (Z ∘ φ) v 0 = meanSpeed p n e Y v-meanSpeed p m e Z (φ v) := by
  rw [dFastLoad,secant,seen_mean h.pair.order.2,lp.coeFn_sub,Pi.sub_apply,
    h.first.actual_mean (h.main hv),h.second.actual_mean (h.other hv)]
  rfl

theorem ratio (hv : v ∈ Icc τ t) :
    matchedSpeed p n m e Y Z φ v-1 =
      dFastLoad p n s e Y (Z ∘ φ) v 0 / meanSpeed p m e Z (φ v) := by
  rw [matchedSpeed,h.speed hv,sub_div,div_self (h.second.speed_pos (h.other hv)).ne']

theorem slip : TimeCurve τ t (timeSlip e φ) (fun v => e*(matchedSpeed p n m e Y Z φ v-1)) :=
  ⟨(h.change.cont.sub continuousOn_id).const_mul _,
    (h.curve.speed.sub continuousOn_const).const_mul _,
    fun v hv => ((h.curve.derive _ hv).sub (hasDerivAt_id' v)).const_mul _⟩

theorem fast : Diffusion (fun j => max (μ p 1) (μ p j)) τ t (fastDiff p n s Y (Z ∘ φ))
    (matchedLoad p n m s e Y Z φ) := by
  have hf := h.first.heat_fast.restrict (h.first.positive_start.le.trans h.start)
    h.change.order h.first.exit.2.le
  have hg := h.second.heat_fast.restrict (h.second.positive_start.le.trans h.start')
    h.change.order' h.second.exit.2.le
  have hi := hg.time_change (h.second.velocity.restrict h.start' h.second.exit.2.le) h.change h.curve
  apply Diffusion.with_gap
  · refine (hf.seen_diff hi h.pair.order.2 n).congr (fun _ _ => rfl) ?_
    intro v _
    dsimp only [matchedLoad,matchedSpeed,dFastLoad,secant,fastInput,Function.comp_apply]
    simp only [seen_sub h.pair.order.2,seen_smul h.pair.order.2,
      seen_project h.pair.order.2 h.pair.sub,seen_project h.pair.order.2 (Subrank.refl n),sub_add_eq_sub_sub]
  · intro v hv
    rw [fastDiff,seen_mean h.pair.order.2,lp.coeFn_sub,Pi.sub_apply]
    exact sub_eq_zero.mpr (h.equal v hv)

end Aligned

end FoldManifolds
