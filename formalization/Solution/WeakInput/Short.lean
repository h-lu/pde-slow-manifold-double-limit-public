module
public import Solution.WeakInput.Heat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The initial slow evolution is close to the identity in every observed norm
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}
variable {k₀ z z' : ℕ} {G₀ : ℕ → Path} {U V₀ D₀ C₀ c a₀ : ℝ}
  {f' : Frame} {ν : ℕ → ℝ} {x₀ f₀ : ℝ → X} {y₀ : X}
variable {v₀ v₁ : W} {Y₁ Y₂ : E} {D₁ D₂ D₃ D₄ : ℝ}

theorem start_short (g : CutDomain p l K b C) (h : RootDomain p δ) (hg : EntranceData p n k)
    (hf : Starter p n e A k f) (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1)
    (h₀ : firstLoss p l b C * (J p e:ℝ)⁻¹ ≤ 1/4)
    (hv : v ∈ ballN n (2*p.r)) (hw : w ∈ ballN n (2*p.r))
    (hv' : low p e v = v) (hw' : low p e w = w) (hi : i ∈ Icc (-p.h) p.h) :
    ‖lower p i ((f.start v 0-f.start w 0).snd - ext (v-w))‖ ≤
      (1/4)*‖lower p i (ext (v-w))‖ := by
  obtain ⟨hy,hy'⟩ := hf _ hv hv'
  obtain ⟨hz,hz'⟩ := hf _ hw hw'
  let L := forceLip p l b C
  have hl : 0 ≤ L := g.lip_nonneg
  let c := L*(Real.exp L*(rootLip p+1))
  have hR := h.lip
  have hC : 0 ≤ c := by unfold c; positivity
  have h₁ := (past_bounds p g.order e).2.le
  have h₂ : 0 ≤ last p e := by have := g.entry; have := he.1; unfold last; positivity
  have hp := (((hy.evolution.difference hz.evolution).observed hi.2).slow_heat.restrict
    le_rfl h₁ h₂)
  have hinit : (obs p i (f.start v (past p e)-f.start w (past p e))).snd =
      lower p i (ext (v-w)) := by
    rw [hy',hz',obs,pt_snd,WithLp.sub_snd,pt_snd,pt_snd,← extLI_apply,← extLI_apply,← map_sub]
    rfl
  have H : P (J p e) (lower p i (ext (v-w))) = lower p i (ext (v-w)) := by
    rw [← lower_P _ hi.2,← ext_clip,clip_sub,show clip (J p e) v = _ from hv',
      show clip (J p e) w = _ from hw']
  have hm := hp.short_change (fun j => mul_nonneg he.1.le (μ_nonneg p j))
    (μ_nonneg p (J p e)) (m := J p e) (C := c*‖lower p i (ext (v-w))‖)
    (by simpa only [Function.comp_apply,Pi.sub_apply,hinit] using H) (fun j hj => by
      have hj' : j < J p e := by simpa [keeps,pde,(J_pos p e).ne'] using hj
      exact (mul_le_of_le_one_left (μ_nonneg p j) he').trans (μ_mono p hj'.le))
    (fun r hr => by
      have hr' : r ∈ stepInterval p e := Icc_subset_Icc_right h₂ hr
      refine ((WithLp.norm_snd_le _ _).trans
        (g.lipschitz he hr' hi _ (f.start v r) (f.start w r))).trans ?_
      have ha := g.dependent he hi hy hz hr'
      rw [hy',hz'] at ha
      have ht : L*(r-past p e) ≤ L :=
        mul_le_of_le_one_right hl (by linarith [hr.2,(past_bounds p g.order e).1])
      unfold c
      rw [mul_assoc L, mul_assoc (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul (Real.exp_le_exp.mpr ht)
        (h.seed_lip hg hv hw hi e A) (norm_nonneg _) (Real.exp_pos _).le)) hl)
  simp only [Function.comp_apply,Pi.sub_apply,hinit] at hm
  rw [lower_sub _ hi.2]
  refine hm.trans ?_
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (firstLoss_bound g.order hC h₀) (norm_nonneg _)

end FoldManifolds

