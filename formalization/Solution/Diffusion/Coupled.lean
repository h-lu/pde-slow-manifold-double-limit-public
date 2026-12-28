module
public import Solution.Diffusion.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long-interval control of coupled fast and slow fields
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {e d l u t a b K B c α β r : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g : ℝ → X} {Y Z F G : Path}

structure CoupledScale (d K c : ℝ) : Prop where
  pos : 0 < d
  nn : 0 ≤ K
  unit : 1 ≤ c
  raw : K ≤ c
  fast : 4*K ≤ c*d

theorem coupledScale (hd : 0 < d) (hk : 0 ≤ K) : ∃ c, CoupledScale d K c :=
  ⟨max 1 (max K (4*K/d)),hd,hk,le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (div_le_iff₀ hd).mp ((le_max_right _ _).trans (le_max_right _ _))⟩

def drift (c : ℝ) := 8*c*c

namespace CoupledScale
variable (h : CoupledScale d K c)
include h

theorem cpos : 0 < c := zero_lt_one.trans_le h.unit

theorem drift_pos : 0 < drift c := by have := h.cpos; unfold drift; positivity

theorem balance {Y Z U V D : ℝ} (he : 0 < e) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (hu : 0 ≤ U) (hd : 0 ≤ D)
    (hf : Y ≤ U + (d/2*Y + K*(Z+D))/d)
    (hg : Z ≤ V + e*K*(Y+Z+D)/(e*drift c)) :
    Y+Z ≤ 8*c*(U+V+D) := by
  have h₁ := h.pos
  have h₂ := h.cpos
  have h₃ := h.unit
  have h₄ : Y ≤ 2*U+c*(Z+D) := by
    apply le_of_mul_le_mul_right _ h₁
    have ha := (le_div_iff₀ h₁).mp (show Y-U ≤ (d/2*Y+K*(Z+D))/d by linarith)
    linarith [mul_le_mul_of_nonneg_right h.fast (show 0 ≤ Z+D by positivity),
      mul_nonneg (mul_nonneg h₂.le h₁.le) (show 0 ≤ Z+D by positivity)]
  have h₅ : 8*c*Z ≤ 8*c*V+(Y+Z+D) := by
    have hb := (le_div_iff₀ (mul_pos he h.drift_pos)).mp (show Z-V ≤
      e*K*(Y+Z+D)/(e*drift c) by linarith)
    apply le_of_mul_le_mul_right _ (mul_pos he h₂)
    unfold drift at hb
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.raw
      (show 0 ≤ Y+Z+D by positivity)) he.le]
  linarith [le_mul_of_one_le_left hz h₃,le_mul_of_one_le_left hu h₃,
    le_mul_of_one_le_left hd h₃]

variable {D : ℝ}

theorem weighted (he : 0 < e) (hD : 0 ≤ D)
    (hx : Diffusion ν l u x f) (hz : Diffusion ν' l u z g)
    (hν : ∀ j, d ≤ ν j) (hν' : ∀ j, 0 ≤ ν' j)
    (hf : ∀ t ∈ Icc l u, ‖f t‖ ≤ d/2*‖x t‖ + K*(‖z t‖+D))
    (hg : ∀ t ∈ Icc l u, ‖g t‖ ≤ e*K*(‖x t‖+‖z t‖+D))
    (ht : t ∈ Icc l u) :
    fieldNorm (e*drift c) l x t + fieldNorm (e*drift c) l z t ≤
      8*c*(‖x l‖+‖z l‖+D) := by
  let a := e*drift c
  have ha : 0 < a := mul_pos he h.drift_pos
  have hk := h.nn
  have hd := h.pos
  obtain ⟨Y,hY,hy,h₁⟩ := hx.maximum a
  obtain ⟨Z,hZ,hs,h₂⟩ := hz.maximum a
  have hm (r : ℝ) (hr : r ∈ Icc l u) : fieldWeight a l r*D ≤ D :=
    mul_le_of_le_one_left hD (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sub_nonneg.mpr hr.1)))
  refine (add_le_add (hy _ ht) (hs _ ht)).trans
    (h.balance he hY hZ (norm_nonneg _) hD ?_ ?_)
  · refine h₁ d hd (fun j => (hν _).trans (le_add_of_nonneg_right ha.le)) _ (by positivity) ?_
    intro r hr
    refine (mul_le_mul_of_nonneg_left (hf r hr) (fieldWeight_pos a l r).le).trans ?_
    rw [mul_add,mul_left_comm _ (d/2),mul_left_comm _ K,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (hy _ hr) (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add (hs _ hr) (hm _ hr)) hk)
  · refine h₂ a ha (fun j => le_add_of_nonneg_left (hν' _)) _ (by positivity) ?_
    intro r hr
    refine (mul_le_mul_of_nonneg_left (hg r hr) (fieldWeight_pos a l r).le).trans ?_
    rw [mul_left_comm _ (e*K),mul_add (fieldWeight a l r),mul_add (fieldWeight a l r)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (hy _ hr) (hs _ hr)) (hm _ hr)) (by positivity)

end CoupledScale



def coupledGain (c t : ℝ) := 8*c * Real.exp (drift c * t)

theorem CoupledScale.gain {D T : ℝ} (h : CoupledScale d K c) (he : 0 < e) (hD : 0 ≤ D)
    (hx : Diffusion ν l u x f) (hz : Diffusion ν' l u z g)
    (hν : ∀ j, d ≤ ν j) (hν' : ∀ j, 0 ≤ ν' j)
    (hf : ∀ t ∈ Icc l u, ‖f t‖ ≤ d/2*‖x t‖ + K*(‖z t‖+D))
    (hg : ∀ t ∈ Icc l u, ‖g t‖ ≤ e*K*(‖x t‖+‖z t‖+D))
    (ht : t ∈ Icc l u) (hT : e*(t-l) ≤ T) :
    ‖x t‖ + ‖z t‖ ≤ coupledGain c T*(‖x l‖+‖z l‖+D) := by
  have hh := h.weighted he hD hx hz hν hν' hf hg ht
  have := h.cpos
  rw [fieldNorm,fieldNorm,← mul_add,fieldWeight,neg_mul,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)] at hh
  have hu := Real.exp_le_exp.mpr (show e*drift c*(t-l) ≤ drift c*T by
    rw [mul_comm e,mul_assoc]; exact mul_le_mul_of_nonneg_left hT h.drift_pos.le)
  refine (hh.trans (mul_le_mul_of_nonneg_right hu (by positivity))).trans_eq ?_
  unfold coupledGain; ring


end FoldManifolds
