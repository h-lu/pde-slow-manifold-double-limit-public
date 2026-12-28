module
public import Solution.Point.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changing the high labels at a prescribed chart time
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

theorem label_segment (h₀ : w₀ ∈ ballN n r) (h₁ : w₁ ∈ ballN n r)
    (ht : t ∈ Icc (0:ℝ) 1) : w₀+t • (w₁-w₀) ∈ ballN n r := by
  have hi := (convex_ball (0:W) r).add_smul_sub_mem
    (show w₀ ∈ ball (0:W) r by simpa using h₀.2) (show w₁ ∈ ball (0:W) r by simpa using h₁.2) ht
  refine ⟨?_,by simpa using hi⟩
  change clipCL n _ = _
  simp [map_add,map_smul,map_sub,h₀.1,h₁.1]

theorem label_estimate {F : Chart} (h₀ : w₀ ∈ ballN n r) (h₁ : w₁ ∈ ballN n r)
    (hs : s ≤ p.h) (hf : ∀ w ∈ ballN n r, DifferentiableAt ℝ F (par t w) ∧
      ‖obs p s (fderiv ℝ F (par t w) (par 0 (w₁-w₀)))‖ ≤ R) :
    ‖obs p s (F (par t w₁)-F (par t w₀))‖ ≤ R := by
  let y := fun x : ℝ => par t (w₀+x • (w₁-w₀))
  let f := obsCL hs ∘ F ∘ y
  let g := fun x => obsCL hs (fderiv ℝ F (y x) (par 0 (w₁-w₀)))
  have hd (x) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt f (g x) x := by
    have hy : HasDerivAt y (par 0 (w₁-w₀)) x := by
      have ht' := ((hasDerivAt_id' x).smul_const (par 0 (w₁-w₀))).const_add (par t w₀)
      have hsm (r : ℝ) (w : W) : r • par 0 w = par 0 (r • w) := by
        change par (r*0) (r • w) = _
        rw [mul_zero]
      simpa only [y,id_eq,one_smul,hsm,par_add,add_zero] using ht'
    exact (obsCL hs).hasFDerivAt.comp_hasDerivAt _
      ((hf _ (label_segment h₀ h₁ hx)).1.hasFDerivAt.comp_hasDerivAt _ hy)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := g) (a := 0) (b := 1)
    (fun _ hx => (hd _ hx).hasDerivWithinAt)
    (fun _ hx => (hf _ (label_segment h₀ h₁ (Ico_subset_Icc_self hx))).2)
    _ (right_mem_Icc.mpr zero_le_one)
  simpa [f,y,obs_sub p hs] using hh

theorem TailBounds.label (h : TailBounds p n e E₀ m₀)
    (ht : t ∈ Icc 0 (horizon p e)) (h₀ : w₀ ∈ ballN n (2*p.r)) (h₁ : w₁ ∈ ballN n (2*p.r))
    (hs : s ∈ Icc (-p.h) p.h) (hj : J p e ≤ j) :
    ‖obs p s (remainder p n e m₀ j (par t w₁)-remainder p n e m₀ j (par t w₀))‖ ≤
      E₀ * logLoss p j * ‖lower p s (ext (w₁-w₀))‖ := by
  refine label_estimate h₀ h₁ hs.2 (fun w hw => ?_)
  obtain ⟨hc,_,hv⟩ := h (par t w) ⟨ht,hw⟩ j hj
  rw [logLoss,← mul_assoc]
  exact ⟨hc.differentiableAt one_ne_zero,(hv s hs).2 _⟩


theorem label_tail (hL : 0 < p.L) (hs : s ∈ Icc (-p.h) p.h) (hn : 0 < n)
    (w : W) :
    ‖lower p s (ext (w-clip n w))‖ ≤ lengthFactor p * rankRate p s n * ‖w‖ := by
  have hh := lower_tail_estimate p hs.2 (ext w) n
  rw [show ext (w-clip n w) = ext w-ext (clip n w) from extLI.map_sub _ _,ext_clip]
  rw [norm_ext] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (weight_to_power hL hs hn) (norm_nonneg _))

theorem rankRate_mono (hs : s ≤ p.h) (hn : 0 < n) (hnm : n ≤ m) :
    rankRate p s m ≤ rankRate p s n :=
  Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hnm)
    (sub_nonpos.mpr hs)

theorem rankRate_pos (p : Data) (s : ℝ) (hn : 0 < n) : 0 < rankRate p s n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

theorem tail_exponent (h : E₀ * logLoss p (J p e) ≤ 1/2) (hE : 0 ≤ E₀)
    (hn : J p e ≤ n) (s : ℝ) :
    E₀ * (n:ℝ)^(s-p.h-1) ≤ rankRate p s n := by
  have hj := J_pos p e
  have hj' : 1 ≤ (J p e:ℝ) := Nat.one_le_cast.mpr hj
  have hi : (n:ℝ)⁻¹ ≤ (J p e:ℝ)^(-deltaH p) := by
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hj') (Nat.cast_le.mpr hn)
      (by norm_num : (-1:ℝ) ≤ 0)).trans (Real.rpow_le_rpow_of_exponent_le hj'
        (by unfold deltaH; linarith [min_le_right p.h 1]))
  have hi' : E₀ * (n:ℝ)⁻¹ ≤ 1 := by
    have hz : 0 ≤ (n:ℝ)⁻¹ := by positivity
    have hv := (mul_le_mul_of_nonneg_left (mul_le_mul hi (log2_lower hj)
      (by norm_num) (by positivity)) hE)
    rw [logLoss] at h
    linarith only [hv,h]
  rw [Real.rpow_sub_one (Nat.cast_pos.mpr (hj.trans_le hn)).ne',div_eq_mul_inv,
    mul_left_comm,mul_comm E₀]
  exact mul_le_of_le_one_right (rankRate_nonneg p s n) (by rwa [mul_comm])

structure LabelControl (p : Data) (n : ℕ) (e : ℝ) (f : Frame) : Prop where
  changed : ∀ t ∈ Icc 0 (horizon p e), ∀ w ∈ ballN n (2*p.r), ∀ v ∈ ballN n (2*p.r), low p e w = low p e v →
    ∀ s ∈ Icc (-p.h) p.h, ‖obs p s (f.ψ (par t w)-f.ψ (par t v))‖ ≤
      2*‖lower p s (ext (w-v))‖

theorem RecoveryPlan.labels {E₁ : ℝ} (h : RecoveryPlan p l n K b C M e H N E₀ δ S)
    (ht : TailBounds p n e E₁ (S.m e n))
    (hh : E₁ * logLoss p (J p e) ≤ 1/2) : LabelControl p n e (S.m e n) := by
  constructor
  intro t hv w hw v hv' hi s hs
  have ha : activeLow p n e w = activeLow p n e v := by
    rw [activeLow_apply,activeLow_apply,hw.1,hv'.1,hi]
  have hb : lead p n e (S.m e n) w = lead p n e (S.m e n) v := by
    simp only [lead,started,ha]
  rw [h.identity hv hw,h.identity hv hv',ha,hb,add_sub_add_comm,add_sub_add_left_eq_sub,
    ← map_sub,sub_sub_sub_cancel_right,← obsCL_apply hs.2,map_add]
  have hd : ‖obsCL hs.2 (slowAxis (w-v))‖ = ‖lower p s (ext (w-v))‖ := by
    change ‖pt (lower p s 0) _‖ = _
    rw [lower_zero p hs.2,pt_slow_norm]
    rfl
  refine (norm_add_le _ _).trans ?_
  rw [hd,two_mul]
  exact add_le_add ((ht.label hv hv' hw hs le_rfl).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hh.trans (by norm_num)))) le_rfl


end FoldManifolds
