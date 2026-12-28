module
public import Solution.Shadow.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Physical feedback bounds inside an attracting strip
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n i j : ℕ} {K b C M e t u T a h v α β R L H σ N ι τ d δ r s : ℝ}
  {x y z : E} {X₀ X₁ : X} {w : W} {m : Frame} {S : Family} {Y Z F G : Path}
  {ν : ℕ → ℝ} {f g : ℝ → X}
variable {A : ℝ → E → E} {I : X → X} {V : ℝ → Twin} {x₁ x₂ : Twin}

def feedbackCost (p : Data) (l : ℕ) (b C : ℝ) := 1 + compositionLip p b C l + cutLip p l b C

theorem feedbackCost_pos (p : Data) (l : ℕ) (b C : ℝ) : 0 < feedbackCost p l b C :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (compositionLip_nonneg _ _ _ _))
    (cutLip_nonneg _ _ _ _)

structure Attracting (p : Data) (e a L R t : ℝ) (x : E) : Prop where
  interior : |aMean x| + R + 2*R ≤ p.d
  close : ‖x-pt (flat (aMean x)) 0‖ ≤ R
  clock : |FoldManifolds.clock p e t| ≤ 2*p.b
  slope : fu p.R (aMean x,FoldManifolds.clock p e t,0) ∈ Icc (-L) (-(10*a))

theorem Attracting.shift (h : Attracting p e a L R t x) (hz : ‖z‖ ≤ 2*R)
    (hc : Cutoff p.χ) (hd : 0 < p.d) :
    cutPoint p e t (x-z) = x - z + meanPath p e t ∧
    ‖cutPoint p e t (x-z)-flatPair (aMean x) (FoldManifolds.clock p e t)‖ ≤ 3*R := by
  have h₀ : ‖x‖ ≤ R+|aMean x| := by
    have hi := norm_le_norm_sub_add x (pt (flat (aMean x)) 0)
    rw [pt_fast_norm,norm_flat] at hi
    exact hi.trans (add_le_add h.close le_rfl)
  have h₁ : ‖x-z‖ ≤ p.d := (norm_sub_le _ _).trans (by linarith [h.interior])
  have hh : cutPoint p e t (x-z) = x - z + meanPath p e t := by
    rw [cutPoint,cut_inside p hc hd ((WithLp.norm_fst_le _ _).trans h₁),
      cut_inside p hc hd ((WithLp.norm_snd_le _ _).trans h₁)]
    exact pt_ext (add_zero _).symm (add_comm _ _)
  refine ⟨hh,?_⟩
  rw [hh,show flatPair (aMean x) (FoldManifolds.clock p e t) =
    pt (flat (aMean x)) 0 + meanPath p e t by simp [flatPair,meanPath,pt_add],
    add_sub_add_right_eq_sub,sub_right_comm]
  exact (norm_sub_le _ _).trans (by linarith [h.close])

theorem shift_residual (n : ℕ) (L q a r b : ℝ) (x y u v : X)
    (h : ‖u-v-q • x‖ ≤ r*‖x‖+b*‖y‖) (hs : |q+L|+r ≤ L-8*a) :
    ‖P n u-P n v + L • P n x‖ ≤ (L-8*a)*‖x‖+b*‖y‖ := by
  rw [← P_sub,← P_smul,← P_add]
  refine (norm_P_le _ _).trans ?_
  rw [show u-v+L • x = u-v-q • x+(q+L) • x by rw [add_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_right hs (norm_nonneg x)]

theorem ForceJets.feedback (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (ht : t ∈ stepInterval p e) (hh : Attracting p e a L R t (Y t))
    (hr : 0 < R) (hs : C*e+partialCost p l b C*(3*R) ≤ a) (n : ℕ) :
    FeedbackBound L a e (feedbackCost p l b C) R (offsetLoad p n e L Y t) := by
  have h₀ : |e| ≤ p.b := (abs_of_pos he.1).trans_le he.2
  have hm : |aMean (Y t)| ≤ p.d := by linarith [hh.interior]
  have hu := h.scalar_parameter (h.extra.scalar.1.partial norm_eU) h₀ hm hh.clock
  rw [abs_of_pos he.1] at hu
  let q := fu p.R (aMean (Y t),clock p e t,e)
  have hq : |q+L|+partialCost p l b C*(3*R) ≤ L-8*a := by
    change |q-fu p.R (aMean (Y t),clock p e t,0)| ≤ C*e at hu
    obtain ⟨hl,hh'⟩ := hh.slope
    have ha := hl.trans hh'
    have hc : 0 ≤ a := (add_nonneg (mul_nonneg h.budget.scalar.1.1 he.1.le)
      (mul_nonneg (partialCost_nn _ _ _ _) (by positivity))).trans hs
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2]
  have hhy : p.h ∈ Icc (-p.h) p.h := ⟨by linarith [h.order],le_rfl⟩
  constructor
  · intro x hx y hy
    obtain ⟨h₁,hd⟩ := hh.shift hx h.cutoff h.scale
    obtain ⟨h₂,hd'⟩ := hh.shift hy h.cutoff h.scale
    have hi := h.linearize_pair (h.flat_region h₀ hm hh.clock) (h.mem he ht (Y t-y))
      (h.mem he ht (Y t-x)) hd' hd hhy
    have h₃ : cutPoint p e t (Y t-y)-cutPoint p e t (Y t-x) = x-y := by
      rw [h₂,h₁,add_sub_add_right_eq_sub]; abel
    rw [lower_self,lower_self,lower_self,← fast_sub,← slow_sub,h₃,fast_sub,slow_sub] at hi
    have hd₁ := shift_residual n L q a _ _ _ _ _ _ hi hq
    simp only [offsetLoad,WithLp.add_fst,fast_sub,pt_fst,add_sub_add_comm,sub_sub_sub_cancel_left,
      cutForce_fst,← smul_sub,← P_sub]
    rw [P_sub n (composeX _ _ _ _)]
    exact hd₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by unfold feedbackCost; linarith [cutLip_nonneg p l b C]) (norm_nonneg _)))
  · intro x _ y _
    have hi := (h.estimate he ht hhy n (Y t-y) (Y t-x)).2
    rw [lower_self,obs_self,show Y t-y-(Y t-x) = x-y by abel] at hi
    simp only [offsetLoad,WithLp.add_snd,slow_sub,pt_snd,add_zero,sub_sub_sub_cancel_left]
    rw [slow_sub] at hi
    rw [mul_assoc]
    exact hi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by unfold feedbackCost; linarith [compositionLip_nonneg p b C l]) (norm_nonneg _)) he.1.le)

end FoldManifolds
