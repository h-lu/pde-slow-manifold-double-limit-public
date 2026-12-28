module
public import Solution.LinearFlow.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fréchet derivatives in the initial parameters via the linear mild problem
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path} {x y : E}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

theorem VarPath.congr (hv : VarPath p n e Y s Z) (hz : EqOn Z G (stepInterval p e)) :
    VarPath p n e Y s G :=
  (Evolution.congr_path hv hz).change_source (fun _ ht => by dsimp only; rw [hz ht])

theorem derivative_from_initial {B D R : ℝ} {Z H : W → E} {U T : W →L[ℝ] E}
    (hb : 0 < B) (hd : 0 ≤ D) (hr : 0 ≤ R) (hi : HasFDerivAt H U w)
    (hz : ∀ᶠ v in 𝓝 w, ‖Z v-Z w-T (v-w)‖ ≤ B * (‖H v-H w-U (v-w)‖ +
      D*(R*‖H v-H w‖)^2)) : HasFDerivAt Z T w := by
  obtain ⟨k,hk,h₁⟩ := hi.isBigO_sub.exists_pos
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have ht : Tendsto (fun v => D*(R*k)^2*‖v-w‖) (𝓝 w) (𝓝 0) := by
    simpa using! (continuous_const.mul (continuous_id'.sub (continuous_const (y := w))).norm :
      Continuous (fun v => D*(R*k)^2*‖v-w‖)).tendsto w
  have he : 0 < c/(2*B) := by positivity
  filter_upwards [hz,h₁.bound,hi.isLittleO.bound he,ht.eventually (gt_mem_nhds he)] with v hv h₂ h₃ h₄
  refine hv.trans ((mul_le_mul_of_nonneg_left (add_le_add h₃ ?_) hb.le).trans_eq
    (show B*(c/(2*B)*‖v-w‖+c/(2*B)*‖v-w‖) = c*‖v-w‖ by field_simp; ring))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left h₂ hr) 2) hd).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h₄.le (norm_nonneg (v-w)))

namespace ForceJets
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
include h he

theorem linear_map (hy : ContinuousOn Y (stepInterval p e)) (ht : t ∈ stepInterval p e) (n : ℕ) :
    ∃ T : E →L[ℝ] E, ∀ V, VarPath p n e Y 0 V → T (V (past p e)) = V t := by
  choose U hu hu₀ using h.variation he hy n 0
  let a : E →ₗ[ℝ] E :=
    { toFun := fun x => U x t
      map_add' := by
        intro x y
        have ha := (hu x).add (hu y)
        rw [zero_add] at ha
        exact h.unique he (hu (x+y)) ha (by rw [hu₀,Pi.add_apply,hu₀,hu₀]) ht
      map_smul' := by
        intro c x
        have hs := (hu x).scalar c
        rw [mul_zero] at hs
        exact h.unique he (hu (c • x)) hs (by rw [hu₀,Pi.smul_apply,hu₀]) ht }
  have ha (x : E) : ‖a x‖ ≤ flowCost p l b C e * ‖x‖ := by
    simpa only [hu₀] using! h.uniform he (hu x) ht
  exact ⟨a.mkContinuous _ ha,fun V hv => h.unique he (hu _) hv (hu₀ _) ht⟩

theorem differentiable (he' : e ≤ 1) {Z : W → Path} {T : W →L[ℝ] E}
    (hz : ∀ᶠ v in 𝓝 w, Extended p n e (past p e) (last p e) (Z v))
    (hi : HasFDerivAt (fun v => Z v (past p e)) T w) (ht : t ∈ stepInterval p e) :
    DifferentiableAt ℝ (fun v => Z v t) w ∧
      ∀ u V, VarPath p n e (Z w) 0 V → V (past p e) = T u →
        fderiv ℝ (fun v => Z v t) w u = V t := by
  have hw := hz.self_of_nhds
  obtain ⟨U,hu⟩ := h.linear_map he hw.continuous ht n
  have H : HasFDerivAt (fun v => Z v t) (U ∘L T) w := by
    have hd := h.stepLength_pos he
    have hj := h.jacLip_nn
    refine derivative_from_initial (flowCost_pos p l b C e)
      (D := stepLength p e * (2*jacLip p l b C M)) (by positivity)
      (flowCost_pos p l b C e).le hi ?_
    filter_upwards [hz] with v hv
    obtain ⟨V,hV,hV₀⟩ := h.variation he hw.continuous n 0 (T (v-w))
    have heq := h.remainder he he' hw hv hV ht
    rw [← hu V hV,hV₀,← mul_assoc (stepLength p e)] at heq
    exact heq
  refine ⟨H.differentiableAt,fun u V hV hi => ?_⟩
  rw [H.fderiv,ContinuousLinearMap.comp_apply,← hi,hu V hV]

theorem derivative_path (he' : e ≤ 1) {Z : W → Path} {T : W →L[ℝ] E}
    (hz : ∀ᶠ v in 𝓝 w, Extended p n e (past p e) (last p e) (Z v))
    (hi : HasFDerivAt (fun v => Z v (past p e)) T w) (u : W) :
    VarPath p n e (Z w) 0 (fun t => fderiv ℝ (fun v => Z v t) w u) := by
  obtain ⟨V,hV,hV₀⟩ := h.variation he hz.self_of_nhds.continuous n 0 (T u)
  exact hV.congr fun _ ht => ((h.differentiable he he' hz hi ht).2 u V hV hV₀).symm

end ForceJets


end FoldManifolds
