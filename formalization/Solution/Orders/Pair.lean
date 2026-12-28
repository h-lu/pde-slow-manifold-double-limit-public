module
public import Solution.Orders.Secant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Observed fast and slow differences on the common modes
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}

def fastDiff (p : Data) (n : ℕ) (s : ℝ) (Y Z : Path) (t : ℝ) :=
  seen p n s ((Y t).fst-(Z t).fst)
def slowDiff (p : Data) (n : ℕ) (s : ℝ) (Y Z : Path) (t : ℝ) :=
  seen p n s (wavePath Y t-wavePath Z t)
def secant (p : Data) (n : ℕ) (s e : ℝ) (F : Scalar) (w w' : E) :=
  seen p n s (composeX p F e w-composeX p F e w')
def dFastLoad (p : Data) (n : ℕ) (s e : ℝ) (Y Z : Path) (t : ℝ) :=
  secant p n s e p.R.f (Y t) (Z t)
def dSlowLoad (p : Data) (n : ℕ) (s e : ℝ) (Y Z : Path) (t : ℝ) :=
  e • Q (secant p n s e p.R.g (Y t) (Z t))

structure OrderPair (p : Data) (n m l : ℕ) (K b C e u v r a s Δ : ℝ) (Y Z : Path) : Prop where
  low : MovingFields p n l K b C e u r a Y
  high : MovingFields p m l K b C e v r a Z
  sub : Subrank n m
  order : s ∈ Icc (-p.h) p.h
  input : ‖obs p s (Y 0-Z 0)‖ ≤ Δ
  ranks : n = m ∨ 0 < n ∧ (n:ℝ)^(s-p.h-2) ≤ Δ

theorem observed_components (p : Data) (s : ℝ) (w w' : E) :
    ‖lower p s (w.fst-w'.fst)‖ ≤ ‖obs p s (w-w')‖ ∧
    ‖lower p s (w.snd-w'.snd)‖ ≤ ‖obs p s (w-w')‖ :=
  ⟨WithLp.norm_fst_le _ (obs p s (w-w')),WithLp.norm_snd_le _ (obs p s (w-w'))⟩

theorem observed_sum (p : Data) (s : ℝ) (w w' : E) :
    ‖obs p s (w-w')‖ ≤ ‖lower p s (w.fst-w'.fst)‖+‖lower p s (w.snd-w'.snd)‖ :=
  norm_pt_le _ _

theorem Diffusion.seen_diff (h : Diffusion ν τ u f g) (h' : Diffusion ν τ u f' g')
    (hs : s ≤ p.h) (n : ℕ) :
    Diffusion ν τ u (fun t => seen p n s (f t-f' t)) (fun t => seen p n s (g t-g' t)) :=
  ((h.sub h').observe hs).project _

namespace OrderPair
variable (o : OrderPair p n m l K b C e u v r a s Δ Y Z)
include o

theorem nn : 0 ≤ Δ := (norm_nonneg _).trans o.input

theorem clock_eq (ht : t ∈ Icc 0 u) (ht' : t ∈ Icc 0 v) :
    wavePath Y t-wavePath Z t = (Y t).snd-(Z t).snd := by
  change Q _-Q _ = _
  rw [Q,Q,P_one,P_one,sub_sub_sub_comm]
  change _- (flat (bMean (Y t))-flat (bMean (Z t))) = _
  rw [o.low.clock _ ht,o.high.clock _ ht',sub_self,sub_zero]

theorem initial : ‖fastDiff p n s Y Z 0‖ ≤ Δ ∧ ‖slowDiff p n s Y Z 0‖ ≤ Δ := by
  obtain ⟨h₁,h₂⟩ := observed_components p s (Y 0) (Z 0)
  rw [slowDiff,o.clock_eq (left_mem_Icc.mpr o.low.heat.order)
    (left_mem_Icc.mpr o.high.heat.order)]
  exact ⟨(seen_bound _ _ _ _).trans (h₁.trans o.input),
    (seen_bound _ _ _ _).trans (h₂.trans o.input)⟩

theorem fast (hT : T ∈ Icc 0 u) (hT' : T ≤ v) :
    Diffusion (μ p) 0 T (fastDiff p n s Y Z) (dFastLoad p n s e Y Z) := by
  have hi := (o.low.heat_fast.restrict le_rfl hT.1 hT.2).seen_diff
    (o.high.heat_fast.restrict le_rfl hT.1 hT') o.order.2 n
  exact hi.load_eq (fun t _ => by
    dsimp only [dFastLoad,secant,Function.comp_apply,fastInput]
    simp only [seen_sub o.order.2,seen_project o.order.2 o.sub,seen_project o.order.2 (Subrank.refl n)])

theorem slow (hT : T ∈ Icc 0 u) (hT' : T ≤ v) :
    Diffusion (fun j => e*μ p j) 0 T (slowDiff p n s Y Z) (dSlowLoad p n s e Y Z) := by
  have hi := (o.low.heat.restrict le_rfl hT.1 hT.2).seen_diff
    (o.high.heat.restrict le_rfl hT.1 hT') o.order.2 n
  exact hi.load_eq (fun t _ => by
    dsimp only [dSlowLoad,secant,feedPath,waveForce]
    simp only [seen_sub o.order.2,seen_smul o.order.2,seen_Q o.order.2,seen_project o.order.2 o.sub,
      seen_project o.order.2 (Subrank.refl n),Q_sub,smul_sub])

end OrderPair

end FoldManifolds
