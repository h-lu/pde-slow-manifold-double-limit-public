module
public import Solution.Rank.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuity of a mixed solution under convergence of its boundary and source data
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {ι : Type} {φ : Filter ι} {p : Data} {e t : ℝ} {A B : ι → Path}
  {Y Z : Path} {s : ι → ℝ}
variable {l n j : ℕ} {K b C M H N δ τ : ℝ} {r : ι → ℕ} {x y : E} {u : ι → E}
variable {U V G G' : ι → Path} {P F : Path} {a R ε : ℝ}

theorem ResponseGate.boundary_stability (g : ResponseGate p e j K R H N)
    (hτ : τ ∈ stepInterval p e) (hY : Evolution p pde e (past p e) (last p e) Y F)
    (hb : EdgeMatch p e j Y P)
    (hs : ∀ t ∈ stepInterval p e,
      StepSource p e j K R (Y t-boundaryError p e j P t) (F t-Z t))
    (hε : 0 ≤ ε) (ha : |tilt p e 0 j τ*(Y τ).snd j| ≤ ε)
    (hz : ∀ t ∈ stepInterval p e, ‖tilting p e 0 j Z t‖ ≤ ε)
    (ht : t ∈ stepInterval p e) :
    ‖tilting p e 0 j (Y-boundaryError p e j P) t‖ ≤ N^17*ε := by
  let G := extendPath g.span (pathOf p e (tilting p e 0 j F))
  have hc : Continuous G := extendPath_continuous _ _
  have he : EqOn G (tilting p e 0 j F) (stepInterval p e) := by
    intro r hr
    rw [show G r = _ from extendPath_mem _ _ hr]
    exact pathOf_apply (tilting_continuous _ _ _ _ hY.2.2.1) _
  have hh := (shiftHeat_iff hY.2.1 hY.2.2.1 he).mpr hY.2.2.2.2
  have hd : (tilting p e 0 j Y τ).snd j = tilt p e 0 j τ * (Y τ).snd j := by
    rw [tilting,WithLp.smul_snd,lp.coeFn_smul]; rfl
  have hi := hb.tilted.inverse hτ hc hd hh
  have h₀ : tilting p e 0 j (Y-boundaryError p e j P) =
      tilting p e 0 j Y - edgeLift p e j (tilting p e 0 j P) := by
    ext1 r
    change tilt p e 0 j r • (Y r-(tilt p e 0 j r)⁻¹ • _) = _
    rw [smul_sub,smul_inv_smul₀ (tilt_pos _ _ _ _ _).ne']
    rfl
  refine g.stability hτ hc (h₀.symm ▸ hi) ?_ hε ha hz ht
  intro r hr
  rw [he hr,tilting,tilting,tilting,← smul_sub]
  exact (hs r hr).scale _

theorem mixed_error_limit (g : ResponseGate p e j K R H N)
    (ht : ∀ᶠ i in φ, s i ∈ stepInterval p e) (hs : Tendsto s φ (𝓝 τ))
    (hA : ∀ᶠ i in φ, Evolution p pde e (past p e) (last p e) (A i) (G i))
    (hB : ∀ᶠ i in φ, EdgeMatch p e j (A i) (B i))
    (hb : PathLimit p e φ B 0)
    (ha : Tendsto (fun i => (A i (s i)).snd j) φ (𝓝 0))
    (hf : ∀ U : ι → Path, PathLimit p e φ U 0 →
      ∃ Z : ι → Path, PathLimit p e φ Z 0 ∧ ∀ᶠ i in φ, ∀ t ∈ stepInterval p e,
        StepSource p e j K R (A i t-U i t) (G i t - Z i t)) :
    PathLimit p e φ A 0 := by
  let U := fun i => boundaryError p e j (B i)
  have hu : PathLimit p e φ U 0 := boundary_limit hb g.span j
  obtain ⟨Z,hz,hh⟩ := hf _ hu
  have ha' := (((tilt_continuous p e 0 j).tendsto _).comp hs).mul ha
  rw [mul_zero] at ha'
  have hm : PathLimit p e φ (fun i => tilting p e 0 j (A i-U i)) 0 := by
    refine PathLimit.of_estimate continuousOn_const (C := N^17) ?_
    intro ε hε
    filter_upwards [hA,hB,ht,hh,(hz.weight j).uniform_zero hε,
      Metric.tendsto_nhds.mp ha' ε hε] with i h₁ h₂ h₃ h₄ h₅ h₆ t ht'
    rw [Pi.zero_apply,sub_zero]
    rw [Real.dist_eq,sub_zero] at h₆
    exact g.boundary_stability h₃ h₁ h₂ h₄ hε.le h₆.le h₅ ht'
  simpa only [untilting_tilting,sub_add_cancel,add_zero] using (hm.unweight j).add hu

theorem mixed_solution_limit (g : ResponseGate p e j K R H N)
    (ht : ∀ᶠ i in φ, s i ∈ stepInterval p e) (hs : Tendsto s φ (𝓝 τ))
    (hτ : τ ∈ stepInterval p e)
    (hA : ∀ᶠ i in φ, Evolution p pde e (past p e) (last p e) (A i) (G i))
    (hY : Evolution p pde e (past p e) (last p e) Y F)
    (hB : ∀ᶠ i in φ, EdgeMatch p e j (A i) (B i)) (hP : EdgeMatch p e j Y P)
    (hc : ContinuousOn P (stepInterval p e)) (hb : PathLimit p e φ B P)
    (ha : Tendsto (fun i => (A i (s i)).snd j) φ (𝓝 ((Y τ).snd j)))
    (hf : ∀ U : ι → Path, PathLimit p e φ U Y →
      ∃ Z : ι → Path, PathLimit p e φ Z F ∧ ∀ᶠ i in φ, ∀ t ∈ stepInterval p e,
        StepSource p e j K R (A i t-U i t) (G i t - Z i t)) :
    PathLimit p e φ A Y := by
  refine PathLimit.of_diff (mixed_error_limit g ht hs
    (G := fun i => G i-F) (hA.mono fun _ hi => hi.difference hY)
    (hB.mono fun _ hi => hi.sub hP) (hb.diff hc) ?_ ?_) hY.2.1
  · have hh := (slowRow j).continuous.continuousAt.tendsto.comp
      ((PathLimit.const hY.2.1).eval hτ hs ht)
    change Tendsto (fun i => (Y (s i)).snd j) φ (𝓝 ((Y τ).snd j)) at hh
    simpa only [Pi.sub_apply,WithLp.sub_snd,lp.coeFn_sub,sub_self] using! ha.sub hh
  · intro U hU
    have hm : PathLimit p e φ (fun i => U i + Y) Y := by
      simpa only [zero_add] using hU.add (PathLimit.const hY.2.1)
    obtain ⟨Z,hz,hh⟩ := hf _ hm
    refine ⟨_,hz.diff hY.2.2.1,?_⟩
    filter_upwards [hh] with i hi r hr
    simp only [Pi.sub_apply,sub_sub_sub_cancel_right]
    rw [sub_right_comm,← sub_add_eq_sub_sub]
    exact hi r hr

end FoldManifolds

