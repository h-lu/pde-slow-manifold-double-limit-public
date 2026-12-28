module
public import Solution.Continuation.Feedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast coordinate secants along paths of the same rank
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n m j k : ℕ} {K b C M e τ s t r i H ζ θ L R U D₀ a u z : ℝ}
  {Y Z F G W₀ V : Path} {x y w v : E} {f g : ℝ → ℝ}
variable {U₀ : ℝ}
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
  (g₀ : BandGate p e j (forceLip p l b C) (remoteBase p l b C e) H D₀)
  (hr : DiagonalTest p n e j (D₀^6)) (hn : keeps n j)

def fastSegment (Z : Path) (f : ℝ → ℝ) (k : ℕ) (t s : ℝ) :=
  Z t + (s * f t) • fastUnit k

def secantRow (p : Data) (n : ℕ) (e : ℝ) (Z : Path) (f : ℝ → ℝ) (k : ℕ) (t : ℝ) :=
  ∫ s in (0:ℝ)..1, fastDiagonal p n e k t (fastSegment Z f k t s)

include h he

theorem ForceJets.secant_identity (ht : t ∈ stepInterval p e) (n k : ℕ) (Z : Path) (f : ℝ → ℝ) :
    fastRow k (cutForce p n e t (Z t + f t • fastUnit k) - cutForce p n e t (Z t)) =
      secantRow p n e Z f k t * f t := by
  have hc : Continuous (fun s => fastDiagonal p n e k t (fastSegment Z f k t s)) :=
    (h.fastDiagonal_continuous he n k).comp_continuous
      (f := fun s => (t,fastSegment Z f k t s)) (by unfold fastSegment; fun_prop)
      (fun _ => ⟨ht,trivial⟩)
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun s _ => h.fast_row_line he ht n k (Z t) (f t) s)
    ((continuous_const.mul hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,one_mul,zero_mul,zero_smul,add_zero] at hd
  rw [map_sub,mul_comm]
  exact hd.symm

include g₀ hr hn

theorem DiagonalTest.secant (hk : CloseFast p e j k) (hc : ContinuousOn Z (stepInterval p e))
    (hz : ∀ t ∈ stepInterval p e, fluc n (Z t)) (hf : ContinuousOn f (stepInterval p e)) :
    RowFactor (past p e) (last p e) (fastGap p e j k) (D₀^6) (secantRow p n e Z f k) := by
  let S := stepInterval p e ×ˢ (univ : Set ℝ)
  have hZ := hc.comp (continuousOn_fst (s := S)) fun _ hx => hx.1
  have hF := hf.comp (continuousOn_fst (s := S)) fun _ hx => hx.1
  have hw : ContinuousOn (Function.uncurry (fastSegment Z f k)) S :=
    hZ.add ((continuousOn_snd.fun_mul hF).smul continuousOn_const)
  refine RowFactor.average (one_le_pow₀ g₀.one) g₀.span
    ((h.fastDiagonal_continuous he n k).comp
      (f := fun x : ℝ × ℝ => (x.1,fastSegment Z f k x.1 x.2)) (continuousOn_fst.prodMk hw)
      (fun _ hx => ⟨hx.1,trivial⟩)) (fun s => hr k hk _ ?_ ?_)
  · exact hw.comp (f := fun r => (r,s)) (continuousOn_id.prodMk continuousOn_const)
      (fun _ hx => ⟨hx,trivial⟩)
  · exact fun r hr => (hz r hr).add
      ((fastUnit_fluc (hk.kept g₀.length g₀.parameter g₀.row hn)).smul _)

end FoldManifolds

