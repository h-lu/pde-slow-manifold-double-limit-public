module
public import Solution.Recovery.Chart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lipschitz estimates on the open neighborhood of the two end sections
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {a d P₀ : ℝ}

theorem jetDomain_convex (p : Data) (e : ℝ) : Convex ℝ (jetDomain p e) := by
  let f := timeCL.toLinearMap
  let g := labelCL.toLinearMap
  have h : jetDomain p e =
      ((f ⁻¹' Ioo (past p e) (last p e)) ∩ (g ⁻¹' ball 0 (2*p.r))) ∩
        (f ⁻¹' Ioo (past p e/2) (last p e - p.b/(4*e))) := by
    ext x
    simp only [jetDomain,wideSet,mem_inter_iff,mem_preimage,mem_ofPred_eq,mem_Ioo,mem_ball,
      dist_zero_right]
    change _ ↔ (x.fst ∈ Ioo (past p e) (last p e) ∧ ‖x.snd‖ < 2*p.r) ∧
      past p e/2 < x.fst ∧ x.fst < last p e-p.b/(4*e)
    rw [lt_sub_comm]
    rfl
  rw [h]
  exact (((convex_Ioo _ _).linear_preimage f).inter ((convex_ball _ _).linear_preimage g)).inter
    ((convex_Ioo _ _).linear_preimage f)

theorem jetDomain_pair (hx : x ∈ jetDomain p e) (hv : ‖v‖ < 2*p.r) :
    par x.fst v ∈ jetDomain p e := ⟨⟨hx.1.1,hv⟩,hx.2⟩

theorem same_time_lip {G : Chart} (hx : x ∈ jetDomain p e) (hy : y ∈ jetDomain p e)
    (ht : x.fst = y.fst) (ha : 0 ≤ a)
    (hd : ∀ z ∈ jetDomain p e, DifferentiableAt ℝ G z)
    (hb : ∀ z ∈ jetDomain p e, ∀ v : W, ‖fderiv ℝ G z (par 0 v)‖ ≤ a*‖v‖) :
    ‖G x - G y‖ ≤ a*‖x.snd - y.snd‖ := by
  let F := fun v : W => par x.fst v
  have hF (v : W) : HasFDerivAt F parLabel v := by
    have he : F = fun w => par x.fst 0 + parLabel w := by
      ext1 w; simp [F,par_add]
    rw [he]
    exact parLabel.hasFDerivAt.const_add _
  have hz (z : W) (h : z ∈ ball 0 (2*p.r)) : F z ∈ jetDomain p e :=
    jetDomain_pair hx (by simpa using h)
  have hh := (convex_ball (0:W) (2*p.r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ) (f := G ∘ F) (f' := fun v => (fderiv ℝ G (F v)).comp parLabel)
    (fun z h => ((hd _ (hz z h)).hasFDerivAt.comp z (hF z)).hasFDerivWithinAt)
    (fun z h => ContinuousLinearMap.opNorm_le_bound _ ha (hb _ (hz z h)))
    (x := y.snd) (y := x.snd) (by simpa using hy.1.2) (by simpa using hx.1.2)
  rw [Function.comp_apply,Function.comp_apply,show F y.snd = y from par_ext ht rfl] at hh
  exact hh

theorem StarterBounds.lip (hs : StarterBounds p S n e E₀) (hE : 0 ≤ E₀)
    (hh : 1/2 < p.h) (hx : x ∈ jetDomain p e) (hy : y ∈ jetDomain p e) :
    ‖starterMap p n e (S.m e n) x - starterMap p n e (S.m e n) y‖ ≤
      E₀*(2+(J p e:ℝ)^2)*‖x-y‖ := by
  apply (jetDomain_convex p e).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := starterMap p n e (S.m e n)) (fun z (hz : z ∈ jetDomain p e) => (hs.smooth _ (wide_step hz.1) _ hz.1.2).differentiableAt
      one_ne_zero) _ hy hx
  intro z hz
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  obtain ⟨ha,hb⟩ := activeLow_mem n e hz.1.2
  have ht := hs _ ha hb _ (wide_step hz.1)
  let B := fderiv ℝ (starterMap p n e (S.m e n)) (par z.fst (activeLow p n e z.snd))
  have ht' : ‖B (par 1 0)‖ ≤ E₀*(1+(J p e:ℝ)^2) := ht.2.1
  have hv := (ht.2.2.2 p.h ⟨by linarith,le_rfl⟩).1 (activeLow p n e u.snd)
  rw [obs_self,lower_self,norm_ext] at hv
  have hu := starter_derivative hs.smooth hz.1.2 (wide_step hz.1) u
  have ha' : |u.fst| ≤ ‖u‖ := by rw [← Real.norm_eq_abs]; exact WithLp.norm_fst_le _ _
  have hd : ‖activeLow p n e u.snd‖ ≤ ‖u‖ :=
    (activeLow_norm _ _ _ _).trans (WithLp.norm_snd_le _ _)
  change ‖fderiv ℝ _ (par z.fst z.snd) u‖ ≤ _
  rw [hu,par_split (par u.fst (activeLow p n e u.snd)),par_fst,par_snd,map_add,map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul ha' ht' (norm_nonneg _) (norm_nonneg _))
    (hv.trans (mul_le_mul_of_nonneg_left hd hE))).trans_eq (by ring)

namespace JetPlan
variable (q : JetPlan p l n K b C M e H N E₀ S)
include q

theorem tail_lip (hm : J p e ≤ m) (hx : x ∈ jetDomain p e) (hy : y ∈ jetDomain p e) :
    ‖remainder p n e (S.m e n) m x - remainder p n e (S.m e n) m y‖ ≤
      tailJetCost p l b C M H N E₀ * (allTimeCost p l b C e+1) * logLoss p m * ‖x-y‖ := by
  apply (jetDomain_convex p e).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (q.remainder_smooth hz m).differentiableAt one_ne_zero) _ hy hx
  intro z hz
  have hp := q.price_nn
  have hL := zero_le_one.trans (q.all_time hz).one
  have hm' := logLoss_pos p ((J_pos p e).trans_le hm)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hd := q.remainder_derivative hz q.hh (q.all_time hz) hm u
  rw [obs_self] at hd
  exact hd.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (directionNorm_le le_rfl hL u) hp) hm'.le).trans_eq (by ring))

theorem tail_label_lip (hm : J p e ≤ m) (hx : x ∈ jetDomain p e) (hy : y ∈ jetDomain p e)
    (ht : x.fst = y.fst) :
    ‖remainder p n e (S.m e n) m x - remainder p n e (S.m e n) m y‖ ≤
      tailJetCost p l b C M H N E₀ * logLoss p m * ‖x.snd-y.snd‖ := by
  refine same_time_lip hx hy ht
    (mul_nonneg q.price_nn (logLoss_pos _ ((J_pos p e).trans_le hm)).le)
    (fun z hz => (q.remainder_smooth hz m).differentiableAt one_ne_zero) ?_
  intro z hz v
  have hh := q.remainder_label hz q.hh hm v
  rwa [obs_self,lower_self,norm_ext] at hh

end JetPlan

end FoldManifolds
