module
public import Solution.Orders.Heat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Secants of the fast reaction at arbitrary observation order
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

theorem ForceJets.linear_secant (h : ForceJets p l K b C M)
    (hf : ScalarBudget (l+2) b C F) (he : |e| ≤ p.b)
    (ha : |a| ≤ p.d) (hv : |v| ≤ 2*p.b) (he' : |e| ≤ r)
    (hx : w ∈ fieldRegion K b e) (hy : w' ∈ fieldRegion K b e)
    (hr : ‖w-flatPair a v‖ ≤ r) (hr' : ‖w'-flatPair a v‖ ≤ r)
    (hs : s ∈ Icc (-p.h) p.h) :
    ‖lower p s (composeX p F e w-composeX p F e w' -
      (partialScalar F eU (a,v,0) • (w.fst-w'.fst) +
       partialScalar F eV (a,v,0) • (w.snd-w'.snd)))‖ ≤
      slopeCost p l b C*r*(‖lower p s (w.fst-w'.fst)‖+‖lower p s (w.snd-w'.snd)‖) := by
  let U := fieldRegion K b e ∩ closedBall (flatPair a v) r
  let T : E →L[ℝ] X := partialScalar F eU (a,v,0) • fastCL + partialScalar F eV (a,v,0) • slowCL
  have hd : LineDerivOn (fun z => composeX p F e z - T z)
      (fun z => compositionD h.order h.length F e z - T) U :=
    .of_hasFDerivAt fun z hz => (composeX_hasFDerivAt h.order h.length h.alg h.jets
      hf hz.1).sub T.hasFDerivAt
  have hc : Convex ℝ U := (fieldRegion_convex (zero_le_one.trans h.alg.1) b e).inter
    (convex_closedBall _ _)
  have hx' : w ∈ U := ⟨hx,by rwa [mem_closedBall,dist_eq_norm]⟩
  have hy' : w' ∈ U := ⟨hy,by rwa [mem_closedBall,dist_eq_norm]⟩
  change ‖lower p s (composeX p F e w - composeX p F e w' - T (w-w'))‖ ≤ _
  rw [map_sub,sub_sub_sub_comm]
  apply hd.lower_bound hc hs.2 hy' hx'
  intro z hz
  exact h.linear_local hf hz.1 he ha hv he' (by simpa only [mem_closedBall,dist_eq_norm] using hz.2)
    hs (w-w')

def seen (p : Data) (n : ℕ) (s : ℝ) (x : X) := P n (lower p s x)
def missed (p : Data) (n : ℕ) (s : ℝ) (x : X) := ‖lower p s (x-P n x)‖

theorem seen_CL (hs : s ≤ p.h) (n : ℕ) :
    seen p n s = ⇑(projectionCL n ∘L lowerCL hs) := rfl

theorem seen_sub (hs : s ≤ p.h) (n : ℕ) (x y : X) :
    seen p n s (x-y) = seen p n s x-seen p n s y := by simp only [seen,lower_sub _ hs,P_sub]

theorem seen_add (hs : s ≤ p.h) (n : ℕ) (x y : X) :
    seen p n s (x+y) = seen p n s x+seen p n s y := by simp only [seen,lower_add _ hs,P_add]

theorem seen_smul (hs : s ≤ p.h) (n : ℕ) (a : ℝ) (x : X) :
    seen p n s (a • x) = a • seen p n s x := by simp only [seen,lower_smul hs,P_smul]

theorem seen_mean (hs : s ≤ p.h) (n : ℕ) (x : X) : seen p n s x 0 = x 0 := by
  simp [seen,P_apply,show keeps n 0 from by unfold keeps pde; omega,lower_coord p hs]

theorem seen_flat (hs : s ≤ p.h) (n : ℕ) (v : ℝ) : seen p n s (flat v) = flat v := by
  rw [seen,lower_flat _ hs,P_flat]

theorem seen_Q (hs : s ≤ p.h) (n : ℕ) (x : X) : seen p n s (Q x) = Q (seen p n s x) := by
  rw [Q,Q,P_one,P_one,seen_sub hs,seen_flat hs,seen_mean hs]

theorem seen_bound (p : Data) (n : ℕ) (s : ℝ) (x : X) :
    ‖seen p n s x‖ ≤ ‖lower p s x‖ := norm_P_le _ _

theorem seen_le (hs : s ≤ p.h) (n : ℕ) (x : X) : ‖seen p n s x‖ ≤ ‖x‖ :=
  (seen_bound _ _ _ _).trans (norm_lower_le _ hs _)

theorem seen_project (hs : s ≤ p.h) (hn : Subrank n m) (x : X) :
    seen p n s (P m x) = seen p n s x := by
  rw [seen,lower_P _ hs,hn.project]; rfl

theorem seen_split (hs : s ≤ p.h) (hx : P n x = x) (y : X) :
    ‖lower p s (x-y)‖ ≤ ‖seen p n s (x-y)‖ + missed p n s y := by
  rw [seen,missed,← lower_P p hs,P_sub,hx]
  convert norm_sub_le_norm_sub_add_norm_sub (lower p s x) (lower p s (P n y)) (lower p s y) using 1
  · rw [lower_sub p hs]
  · rw [lower_sub p hs,lower_sub p hs,norm_sub_rev (lower p s y)]

theorem missed_input (hs : s ≤ p.h) (hx : P n x = x) (y : X) :
    missed p n s y ≤ ‖lower p s (x-y)‖ := by
  refine norm_le_of_coords (fun j => ?_)
  simp only [lower_coord _ hs,lp.coeFn_sub,Pi.sub_apply,P_apply]
  split
  · rw [sub_self,mul_zero,abs_zero]; exact abs_nonneg _
  next hj => rw [P_eq_iff.mp hx _ hj,zero_sub,sub_zero,mul_neg,abs_neg]

end FoldManifolds
