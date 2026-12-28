module
public import Solution.Continuation.Average
public import Solution.Rank.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The fast diagonal of the cutoff field on a retained trajectory
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n m j k : ℕ} {K b C M e τ s t r i H ζ θ L R U D₀ a u z : ℝ}
  {Y Z F G W₀ V : Path} {x y w v : E} {f g : ℝ → ℝ}

def fastUnit (k : ℕ) : E := pt (axis k) 0

def fastDiagonal (p : Data) (n : ℕ) (e : ℝ) (k : ℕ) (t : ℝ) (x : E) :=
  fastRow k (rhsJac p n e t x (0,fastUnit k))

theorem fastUnit_fluc (hk : keeps n k) : fluc n (fastUnit k) := by
  refine ⟨⟨eq_of_coords fun i => ?_,P_zero _⟩,rfl⟩
  by_cases hi : i = k
  · subst i; simp [fastUnit,P_apply,hk]
  · simp [fastUnit,P_apply,hi]

theorem fastUnit_smul (a : ℝ) (k : ℕ) : a • fastUnit k = pt (a • axis k) 0 :=
  pt_ext rfl (smul_zero a)

theorem fastUnit_norm (k : ℕ) : ‖fastUnit k‖ = 1 := by
  rw [fastUnit,WithLp.prod_norm_eq_of_L2]; simp

namespace ForceJets

variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
include h he

theorem fastDiagonal_continuous (n k : ℕ) :
    ContinuousOn (Function.uncurry (fastDiagonal p n e k)) (stepInterval p e ×ˢ univ) := by
  intro q hq
  have hc := (h.rhs_smooth he hq.1 n q.2).continuousAt_fderiv one_ne_zero
  exact ((fastRow k).continuous.continuousAt.comp (hc.clm_apply continuousAt_const)).continuousWithinAt

theorem fastDiagonal_path (hy : ContinuousOn Y (stepInterval p e)) (n k : ℕ) :
    ContinuousOn (fun t => fastDiagonal p n e k t (Y t)) (stepInterval p e) :=
  (h.fastDiagonal_continuous he n k).comp (f := fun t => (t,Y t)) (continuousOn_id.prodMk hy) fun _ ht => ⟨ht,trivial⟩

theorem fast_row_line (ht : t ∈ stepInterval p e) (n k : ℕ) (x : E) (a s : ℝ) :
    HasDerivAt (fun r => fastRow k (cutForce p n e t (x + (r*a) • fastUnit k)))
      (a * fastDiagonal p n e k t (x + (s*a) • fastUnit k)) s := by
  have hi : HasDerivAt (fun r : ℝ => (t,x + (r*a) • fastUnit k)) (0,a • fastUnit k) s := by
    simpa only [one_mul] using ((hasDerivAt_const s t).prodMk
      ((((hasDerivAt_id' s).mul_const a).smul_const (fastUnit k)).const_add x))
  have hd := ((h.rhs_smooth he ht n _).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hi
  have hf := (fastRow k).hasFDerivAt.comp_hasDerivAt s hd
  rw [show ((0:ℝ),a • fastUnit k) = a • ((0:ℝ),fastUnit k) by simp,
    map_smul,map_smul,smul_eq_mul] at hf
  exact hf

theorem fast_row_derivative (ht : t ∈ stepInterval p e) (n k : ℕ) (x : E) :
    HasDerivAt (fun r : ℝ => force p n e (cutPoint p e t (x + pt (r • axis k) 0)) k)
      (fastDiagonal p n e k t x) 0 := by
  have hd := h.fast_row_line he ht n k x 1 0
  simp only [mul_one,zero_smul,add_zero,one_mul] at hd
  apply hd.congr_of_eventuallyEq
  refine Eventually.of_forall fun r => ?_
  dsimp only
  rw [fastUnit_smul]
  exact ((cutForce_rhs (h.regular he ht _) n).2 k).1.symm

end ForceJets

end FoldManifolds
