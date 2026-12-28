module
public import Solution.Point.EndTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform endpoint and orbit bounds for each selected chart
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
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}

def entranceOrbit (f : Frame) (w : W) : Path := orbit f (par 0 w)

structure PathBounds.Chart (j₀ : PathBounds z) (R₀ e : ℝ) (n : ℕ) (f : Frame) : Prop where
  small : e ≤ j₀.D₀
  ends : ∀ w ∈ ballN n R₀, EndControl p j₀.a e (endFactor z) (f.τ w) (fixedPath f w)
  arcs : ∀ w ∈ ballN n R₀, ∃ u, Flight z j₀.a j₀.r j₀.D₀ j₀.width e n
    (entranceOrbit f w) (f.stop (par 0 w)) u

structure PathBounds.Room (j₀ : PathBounds z) (B₀ R₀ : ℝ) : Prop where
  small : 3*R₀ < p.ρ
  margin : p.ρ+3*R₀ < z.d
  start : (launchCost (chosen p B₀ R₀) q.l q.b q.C+3)*R₀ ≤ j₀.β/2

theorem PathBounds.room (j₀ : PathBounds z) (B₀ : ℝ) :
    ∀ᶠ R₀ in 𝓝[>] (0:ℝ), j₀.Room B₀ R₀ := by
  filter_upwards [tiny_mul 3 q.block.tests.sections.2.1,
    tiny_mul 3 (sub_pos.mpr z.crossing.signs.rho),
    tiny_mul (launchCost {p with B := B₀} q.l q.b q.C+3) (half_pos j₀.radius)]
    with R₀ hr h₁ h₂
  refine ⟨hr,by linarith,?_⟩
  unfold chosen
  rw [launchCost_resize (p := {p with B := B₀})]
  exact h₂.le

structure PathBounds.Step (j₀ : PathBounds z) (a e : ℝ) : Prop where
  time : e ∈ Ioc 0 j₀.E₀
  margin : a*e ≤ j₀.β/2
  tiny : e^10 ≤ z.c/2*e

theorem PathBounds.steps (j₀ : PathBounds z) (a : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), j₀.Step a e := by
  have hi : ∀ᶠ e in 𝓝 (0:ℝ), e^9 ≤ z.c/2 :=
    (show Continuous (fun e : ℝ => e^9) by fun_prop).continuousAt (x := 0) |>.eventually
      (eventually_le_nhds (by simpa using half_pos z.positive))
  filter_upwards [Ioc_mem_nhdsGT j₀.time,tiny_mul a (half_pos j₀.radius),
    hi.filter_mono nhdsWithin_le_nhds] with e he ha hc
  exact ⟨he,ha.le,(pow_succ e 9).trans_le (mul_le_mul_of_nonneg_right hc he.1.le)⟩

theorem StoppedCharts.control
    (h : StoppedCharts (chosen p B₀ R₀) q.l q.K q.b q.C q.M a T c δ S g₀)
    (hr : j₀.Room B₀ R₀) (he : e ∈ Ioc 0 S.ε₀) (hh : j₀.Step a e) (n : ℕ) :
    j₀.Chart R₀ e n ((stoppedFamily (chosen p B₀ R₀) S g₀).m e n) := by
  let p' := chosen p B₀ R₀
  let f := (stoppedFamily p' S g₀).m e n
  obtain ⟨hD,ht,hf⟩ := j₀.small e hh.time
  obtain ⟨c₁,_,_,_,hp⟩ := h.passage.local_graph
  have hl : LocalPassage p' n e c₁ f := (hp _ he n).1
  have hc := h.recovery he n
  have hR : 0 < R₀ := h.root.radius
  have hn : 0 ≤ launchCost p' q.l q.b q.C :=
    mul_nonneg (Real.exp_pos _).le (by linarith [hc.root.lip])
  have hw' {w} (hw : w ∈ ballN n R₀) : w ∈ ballN n (2*p'.r) :=
    ⟨hw.1,by change ‖w‖ < 2*R₀; linarith [hw.2]⟩
  have hd {w} (hw : w ∈ ballN n R₀) :
      ‖lead p' n e (S.m e n) w 0-rootState p'‖+3*‖w‖ ≤ j₀.β := by
    have hi := hc.launch (hw' hw).2 (h.origin _ he n) (h.start e he).2.1.2.1
    have hs := (mul_le_mul_of_nonneg_left hw.2.le (add_nonneg hn (by norm_num : (0:ℝ) ≤ 3))).trans
      hr.start
    linarith only [hi,hs,hh.margin]
  refine ⟨hD,fun w hw => ?_,fun w hw => ?_⟩
  · obtain ⟨_,_,hv,hv',_,hfirst,_⟩ := hl.2.2.2.1 w hw
    have hy := hc.lead_extended (hw' hw).2
    obtain ⟨t,u,hy'⟩ := hf n (lead p' n e (S.m e n) w) hy
      ((le_add_of_nonneg_right (show 0 ≤ 3*‖w‖ by positivity)).trans (hd hw))
    refine hy'.end_near j₀.stage.width j₀.stage.wave j₀.negative hfirst hv.le hr.small hr.margin
      (fun _ hx => (hc.distance (Icc_subset_Icc_right hv'.le hx) (hw' hw)).trans
        (mul_le_mul_of_nonneg_left hw.2.le (by norm_num))) ?_
    intro v h₁ u h₂
    have hx : v ∈ Icc 1 (horizon p' e) := ⟨ht.trans h₁.1,h₁.2.trans hv'.le⟩
    exact (h.remainder_lip he (hw' hw) hx ⟨h₂.1,h₂.2.trans hv'.le⟩).trans
      (mul_le_mul_of_nonneg_right hh.tiny (sub_nonneg.mpr h₂.1))
  · obtain ⟨_,_,hy,_,hs,_⟩ := hl.2.2.2.2 _ (hl.entrance_mem hw)
    have h₀ : entranceOrbit f w 0 = (S.m e n).ψ (par 0 w) := hy.orbit_start
    have hi : ‖entranceOrbit f w 0-rootState p‖ ≤ j₀.β := by
      rw [h₀]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (lead p' n e (S.m e n) w 0) _).trans
        ((add_le_add (hc.distance (left_mem_Icc.mpr hc.horizon_pos.le) (hw' hw)) le_rfl).trans
          (by rw [add_comm]; exact hd hw))
    obtain ⟨t,u,ht'⟩ := hf n (entranceOrbit f w) hy.2.2.2 hi
    exact ⟨u,ht'.first.unique hs.2 ▸ ht'⟩

end FoldManifolds

