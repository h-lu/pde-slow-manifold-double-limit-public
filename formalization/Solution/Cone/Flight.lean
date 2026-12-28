module
public import Solution.Cone.Corridor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a crossing with small fluctuations to a trajectory with controlled velocity
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {q : PreparedModel p} {γ β₀ : ℝ}
variable {z : Corridor q}

namespace Corridor
variable (z : Corridor q)

def waves (r : ℝ) := phaseLip p q.l q.b q.C*r

theorem guide (he : e ∈ Ioc 0 r) (hr : r ≤ min z.R 1)
    (he' : e ≤ z.D) (ha : 0 < a)
    (hy : PhysicalCrossing p n e z.d z.σ z.γ r (waves (q := q) r) Y t u)
    (hδ : waves (q := q) r ≤ z.D) (h₀ : |aMean (Y 0)-ub p| < z.D) :
    Guided p n q.l q.K q.b q.C e u r a q.block.A₂ z.δ q.block.b Y := by
  obtain ⟨hR,h₁⟩ := le_min_iff.mp hr
  have hb := he.2.trans (hR.trans z.crossing.entry)
  have hd := z.crossing.signs.scale.le
  have hv (s) (hs : s ∈ Icc 0 u) : |bMean (Y s)| ≤ p.b := by
    rw [hy.clock_eq _ hs]
    exact clock_on_test q.domain.entry he.1 (Icc_subset_Icc_right hy.test hs)
  have hf (s) (hs : s ∈ Icc 0 u) : Y s ∈ fieldRegion q.K q.b e :=
    q.domain.point_region ((abs_of_pos he.1).trans_le hb) ((hy.trace.size _ hs).trans hd)
      ((hv _ hs).trans (by linarith [q.domain.entry]))
      ((hy.wave _ hs).le.trans (hR.trans z.crossing.scale))
  have hₑ := he.2.trans h₁
  have hm := q.domain.aged_physical ha ⟨he.1,hₑ⟩ h₁ hy.full hf (fun _ hs => (hy.wave _ hs).le)
  refine ⟨⟨hm,hₑ,hy.full,hy.clock_eq⟩,hb,he.2,fun s hs =>
    ⟨(hy.trace.size _ hs).trans z.crossing.mean,(hy.trace.size _ hs).trans hd,hv s hs,?_⟩⟩
  rw [hy.clock_eq _ hs]
  exact (z.reference _ ⟨he.1,he'⟩ _ hy.test _ hδ _ hy.trace h₀ _ hs).le

end Corridor

structure Launch (z : Corridor q) (a D₀ ι s γ : ℝ) : Prop where
  width : ι ∈ Ioc 0 1
  band : EntryBand p z.d s (8*a) γ
  space : s < D₀/4
  time : 8*a < D₀/4
  startup : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
    VelStartup p q.l q.b q.C a D₀ r (z.c*ι) e

theorem Corridor.launch (z : Corridor q) (hi : ι ∈ Ioc 0 1) :
    ∀ᶠ D₀ in 𝓝[>] (0:ℝ), ∃ a s γ, Launch z a D₀ ι s γ := by
  have hq := z.crossing
  filter_upwards [self_mem_nhdsWithin,q.domain.startup hq.signs.sections
    (mul_pos z.positive hi.1)] with D₀ hD hh
  obtain ⟨s,τ,γ,hs,ht,hb⟩ := hq.test.band q.reaction ((le_max_left _ _).trans_lt hq.signs.size)
    hq.mean (show 0 < D₀/4 from by have : 0 < D₀ := hD; positivity)
  refine ⟨τ/8,s,γ,hi,?_,hs,by linarith,hh _ (by linarith [hb.time.1])⟩
  rwa [show 8*(τ/8) = τ by ring]

namespace Launch
variable (L₀ : Launch z a D₀ ι s γ)
include L₀

theorem age : 0 < a := by linarith [L₀.band.time.1]

theorem distance : 0 < D₀ := by linarith [L₀.time,L₀.band.time.1]

theorem band_before (he : 0 < e) (ht : stableEnd p z.σ e < t) : 8*a/e < t := by
  refine lt_trans ?_ ht
  rw [stableEnd,div_lt_div_iff_of_pos_right he]
  linarith [L₀.band.time.2,z.crossing.signs.small.2,q.domain.entry]

theorem centered (he : e ∈ Ioc 0 r) (hr : r ≤ D₀/4)
    (hy : PhysicalCrossing p n e z.d z.σ z.γ r η Y t u)
    (hη : η ≤ γ) (h₀ : |aMean (Y 0)-ub p| < s)
    (hu : 8*a/e ≤ u) (hv : v ∈ Icc 0 (8*a/e)) : ‖Y v-flatPair (ub p) p.b‖ ≤ D₀ := by
  have hi := Icc_subset_Icc_right hu hv
  have hk : e*v ≤ 8*a := by linarith only [(le_div_iff₀ he.1).mp hv.2]
  have hm := L₀.band.trapped z.crossing.signs he.1 hy.trace hη h₀ hi hk
  have hb : |bMean (Y v)-p.b| ≤ 8*a := by
    rw [hy.clock_eq v hi,clock,abs_le]
    constructor <;> linarith [mul_nonneg he.1.le hv.1]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (flatPair (aMean (Y v)) (bMean (Y v))) _).trans
    ((add_le_add ((wave_bound _).trans (hy.wave _ hi).le)
      (flat_distance _ _ _ _)).trans ?_)
  exact (add_le_add hr (add_le_add (hm.le.trans L₀.space.le) hb)).trans (by linarith [L₀.time,L₀.age])

theorem fly (he : e ∈ Ioc 0 r) (hr : r ≤ min z.R 1)
    (he' : e ≤ z.D) (hr' : r ≤ D₀/4) (hh : 2*z.d*e < z.γ*z.σ)
    (hy : PhysicalCrossing p n e z.d z.σ z.γ r (Corridor.waves (q := q) r) Y t u)
    (hδ : Corridor.waves (q := q) r ≤ min z.D γ) (h₀ : |aMean (Y 0)-ub p| < min z.D s)
    (hstart : VelStartup p q.l q.b q.C a D₀ r (z.c*ι) e)
    (hcone : ConeScale p q.block.L z.δ ι z.c (speedError p q.l q.b q.C a r)) :
    Flight z a r D₀ ι e n Y t u := by
  obtain ⟨hδ₁,hδ₂⟩ := le_min_iff.mp hδ
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h₀
  have hq := z.crossing.shrink (he.1.trans_le he.2) (le_min_iff.mp hr).1
  obtain ⟨ht,hu⟩ := hq.signs.times he.1 hy hq.error hh
  have ht' := L₀.band_before he.1 ht
  have hv := ht'.le.trans hy.exit.2.le
  have hm := z.guide he hr he' L₀.age hy hδ₁ h₁
  have hx (v) := L₀.centered (v := v) he hr' hy hδ₂ h₂ hv
  have hrel (v) (hv' : v ∈ Icc (3*a/e) (8*a/e)) :=
    hq.signs.sections.into_cone he.1 L₀.width z.positive z.small
      (hm.relaxed q.domain hstart (Icc_subset_Icc_right hv hv') fun _ hw =>
        hx _ (Icc_subset_Icc_right hv'.2 hw))
  have h₃ : 3*a/e ≤ 8*a/e := div_le_div_of_nonneg_right (by linarith [L₀.age]) he.1.le
  exact ⟨hm,hy,ht',hu,hx,fun _ hv' => (hrel _ hv').2,fun _ hv' =>
    hm.propagate q.domain z.vertical hcone
      (div_le_div_of_nonneg_right (by linarith [L₀.age]) he.1.le) hv'
      (hrel _ (left_mem_Icc.mpr h₃)).1⟩

end Launch

end FoldManifolds
