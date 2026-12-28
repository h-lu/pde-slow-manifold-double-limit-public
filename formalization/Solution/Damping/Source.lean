module
public import Solution.Damping.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast damping and slow feedback from the scalar section hypotheses
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}

def phaseLip (p : Data) (l : ℕ) (b C : ℝ) := compositionLip p b C l + C

theorem ForceJets.phase_nn (h : ForceJets p l K b C M) : 0 ≤ phaseLip p l b C :=
  add_nonneg (compositionLip_nonneg _ _ _ _) h.budget.scalar.1.1

structure WaveRegion (p : Data) (A V r e : ℝ) (x : E) : Prop where
  mean : |aMean x| ≤ A
  clock : |bMean x| ≤ V
  wave : waveSize x ≤ r
  parameter : |e| ≤ r

structure WaveBox (p : Data) (l : ℕ) (K b C M A V L r : ℝ) (B : ℝ → ℝ) : Prop where
  jets : ForceJets p l K b C M
  test : SectionBox p A V L B
  positive : 0 < r
  scale : r ≤ p.d
  entry : r ≤ p.b
  fast : L + (partialCost p l b C+C)*r ≤ μ p 1/2

theorem ForceJets.wave_box (h : ForceJets p l K b C M) (hs : SectionBox p A V L B) :
    ∃ r, WaveBox p l K b C M A V L r B := by
  have hi : ∀ᶠ r' in 𝓝[>] (0:ℝ), L + (partialCost p l b C+C)*r' ≤ μ p 1/2 :=
    ((show Continuous (fun r' : ℝ => L + (partialCost p l b C+C)*r') by fun_prop).continuousAt
      (x := 0) |>.eventually (eventually_le_nhds (by linarith [hs.rate,hs.gap]))).filter_mono
        nhdsWithin_le_nhds
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc 0 p.b ∧ r ∈ Ioc 0 p.d := by
    filter_upwards [Ioc_mem_nhdsGT h.entry,Ioc_mem_nhdsGT h.scale] with r h₁ h₂ using ⟨h₁,h₂⟩
  obtain ⟨r,hr,h₁,h₂⟩ := (hi.and hh).exists
  exact ⟨r,h,hs,h₁.1,h₂.2,h₁.2,hr⟩

namespace WaveBox
variable (q : WaveBox p l K b C M A V L r B)
include q

theorem slopes (hx : WaveRegion p A V r e x) (ha : |aMean x| ≤ p.d)
    (hv : |bMean x| ≤ 2*p.b) :
    |fu p.R (aMean x,bMean x,e)| + partialCost p l b C*r ≤ μ p 1/2 := by
  have hh : |fu p.R (aMean x,bMean x,e) - fu p.R (aMean x,bMean x,0)| ≤ C*r :=
    (q.jets.scalar_parameter (q.jets.extra.scalar.1.partial norm_eU)
      (hx.parameter.trans q.entry) ha hv).trans
        (mul_le_mul_of_nonneg_left hx.parameter q.jets.budget.scalar.1.1)
  have hi := norm_le_norm_sub_add (fu p.R (aMean x,bMean x,e)) (fu p.R (aMean x,bMean x,0))
  simp only [Real.norm_eq_abs] at hi
  linarith [q.fast,q.test.slope hx.mean hx.clock]

theorem mean_error (hx : WaveRegion p A V r e x) (ha : |aMean x| ≤ p.d)
    (hv : |bMean x| ≤ 2*p.b) (hr : Regular p e x) :
    |mode p p.R.f e x 0 - p.R.f (aMean x,bMean x,0)| ≤ phaseLip p l b C * r := by
  have he := hx.parameter.trans q.entry
  have hi := q.jets.strong_lip q.jets.budget.scalar.1
    (q.jets.point_region he ha hv (hx.wave.trans q.scale)) (q.jets.flat_region he ha hv)
  have hl := hi.trans (mul_le_mul_of_nonneg_left ((wave_bound x).trans hx.wave)
    (compositionLip_nonneg _ _ _ _))
  have hh := (coord_le _ 0).trans hl
  rw [flatPair,composeX_flat q.jets.order q.jets.length,lp.coeFn_sub,Pi.sub_apply,
    composeX,pack_apply hr.1,flat_apply,ite_eq_left (rfl : (0:ℕ) = 0)] at hh
  rw [phaseLip,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add hh ((q.jets.scalar_parameter
    q.jets.budget.scalar.1 he ha hv).trans
      (mul_le_mul_of_nonneg_left hx.parameter q.jets.budget.scalar.1.1)))

theorem fast_bound (hx : WaveRegion p A V r e x) (ha : |aMean x| ≤ p.d)
    (hv : |bMean x| ≤ 2*p.b) (hy : source p n e x y) :
    ‖Q y.fst‖ ≤ μ p 1/2*‖Q x.fst‖ + phaseLip p l b C*‖Q x.snd‖ := by
  have he := hx.parameter.trans q.entry
  let w := flatPair (aMean x) (bMean x)
  have hw := q.jets.flat_region he ha hv
  have hi := q.jets.linearize_pair hw (q.jets.point_region he ha hv (hx.wave.trans q.scale))
    hw ((wave_bound x).trans hx.wave) (by rw [sub_self,norm_zero]; exact q.positive.le)
      (s := p.h) ⟨by linarith [q.jets.order],le_rfl⟩
  have hu : x.fst - w.fst = Q x.fst := by rw [Q,P_one]; rfl
  have hz : x.snd - w.snd = Q x.snd := by rw [Q,P_one]; rfl
  change ‖lower p p.h (composeX p p.R.f e x - composeX p p.R.f e w -
    fu p.R (aMean x,bMean x,e) • (x.fst-w.fst))‖ ≤ partialCost p l b C * r *
    ‖lower p p.h (x.fst-w.fst)‖ + compositionLip p b C l * ‖lower p p.h (x.snd-w.snd)‖ at hi
  rw [lower_self,lower_self,lower_self,hu,hz] at hi
  rw [hy.fast]
  change ‖Q (P n (composeX p p.R.f e x))‖ ≤ _
  refine (projected_Q_flat _ _ (p.R.f (aMean x,bMean x,e))).trans ?_
  rw [← composeX_flat q.jets.order q.jets.length]
  refine (norm_le_norm_sub_add (composeX p p.R.f e x-composeX p p.R.f e w) (fu p.R (aMean x,bMean x,e) • Q x.fst)).trans
    ((add_le_add hi le_rfl).trans ?_)
  rw [norm_smul,Real.norm_eq_abs,add_right_comm,← add_mul,add_comm (partialCost _ _ _ _*_)]
  exact add_le_add (mul_le_mul_of_nonneg_right (q.slopes hx ha hv) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right q.jets.budget.scalar.1.1) (norm_nonneg _))

theorem slow_bound (hx : WaveRegion p A V r e x) (ha : |aMean x| ≤ p.d)
    (hv : |bMean x| ≤ 2*p.b) (hy : source p n e x y) (he : 0 ≤ e) :
    ‖Q y.snd‖ ≤ e * phaseLip p l b C * waveSize x := by
  have h₀ := hx.parameter.trans q.entry
  have hh := q.jets.strong_lip q.jets.budget.scalar.2
    (q.jets.point_region h₀ ha hv (hx.wave.trans q.scale)) (q.jets.flat_region h₀ ha hv)
  rw [hy.slow_Q,norm_smul,Real.norm_of_nonneg he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ he
  refine (projected_Q_flat _ _ (p.R.g (aMean x,bMean x,e))).trans ?_
  rw [← composeX_flat q.jets.order q.jets.length]
  exact hh.trans (mul_le_mul (le_add_of_nonneg_right q.jets.budget.scalar.1.1)
    (wave_bound x) (norm_nonneg _) q.jets.phase_nn)

end WaveBox


end FoldManifolds
