module
public import Solution.Pairs.Elliptic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projected sources for mixed derivatives at the spatially constant solution
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}

def loadPair (n : ℕ) (e : ℝ) : X × X →L[ℝ] E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap ∘L
    ((projectionCL n).prodMap (e • (removeCL ∘L projectionCL n)))

theorem loadPair_apply (n : ℕ) (e : ℝ) (x y : X) :
    loadPair n e (x,y) = pt (P n x) (e • Q (P n y)) := rfl

theorem loadPair_bound (n : ℕ) (he : e ∈ Icc 0 1) (x y : X) :
    ‖loadPair n e (x,y)‖ ≤ ‖x‖+‖y‖ := by
  rw [loadPair_apply]
  refine (norm_pt_le _ _).trans (add_le_add (norm_P_le _ _) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) he.2).trans
    ((norm_Q_le _).trans (norm_P_le _ _))

def homPair (p : Data) (e : ℝ) (A : ℝ → ℝ) (t : ℝ) := pt (flat (A t)) (flat (clock p e t))

def pairDrive (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical) (w v : W) : Path :=
  fun t =>
    let x := homPair p e A t
    let u := pureColumn p n e τ A k w t
    let y := pureColumn p n e τ A k v t
    loadPair n e (secondX p p.R.f e x u y,secondX p p.R.g e x u y)

def pairStart (p : Data) (n : ℕ) (k : Critical) (w v : W) := pt (rootQuadratic p n k w v) 0

structure MixedPulse (p : Data) (n : ℕ) (e τ T : ℝ) (A : ℝ → ℝ) (k : Critical)
    (w v : W) (Y : Path) : Prop where
  seed : Y τ = pairStart p n k w v
  evolution : Evolution p pde e τ T Y (fun t => rhsJac p n e t (scalarLift A t) (0,Y t) +
    pairDrive p n e τ A k w v t)

theorem WaveWindow.hom_region (g : WaveWindow p l K b C M e τ T A) (ht : t ∈ Icc τ T) :
    homPair p e A t ∈ fieldRegion K b e :=
  g.flat_region (by rw [abs_of_pos g.small.1]; exact g.small.2)
    (g.band t ht).le (clock_le p g.order g.small (g.range (g.span ht)))

theorem WaveWindow.hom_cont (g : WaveWindow p l K b C M e τ T A) :
    ContinuousOn (homPair p e A) (Icc τ T) :=
  (ptFast.continuous.comp_continuousOn (flatLI.continuous.comp_continuousOn
    g.scalar.continuous)).add (meanPath_continuous p e).continuousOn |>.congr
      fun t _ => by simp only [Pi.add_apply,Function.comp_apply,meanPath,homPair,ptFast_apply,flatLI_apply,pt_add,add_zero,zero_add]

theorem CubicForces.drive_cont (h : CubicForces p l K b C M D₀ H)
    (g : WaveLaunch p n l K b C M e τ T δ A k) (w v : W) :
    ContinuousOn (pairDrive p n e τ A k w v) (Icc τ T) := by
  have hc (F₀ : Scalar) (hf : ScalarBudget (l+4) b D₀ F₀) :
      ContinuousOn (fun t => secondX p F₀ e (homPair p e A t)
        (pureColumn p n e τ A k w t) (pureColumn p n e τ A k v t)) (Icc τ T) :=
    (((h.jet _ hf e).derivative.derivative.cont.comp g.hom_cont
      fun _ ht => g.hom_region ht).clm_apply ((g.pulse w).cont.mono g.span)).clm_apply
        ((g.pulse v).cont.mono g.span)
  exact (loadPair n e).continuous.comp_continuousOn
    ((hc _ h.budget4.scalar.1).prodMk (hc _ h.budget4.scalar.2))

theorem CubicForces.mixed (h : CubicForces p l K b C M D₀ H)
    (g : WaveLaunch p n l K b C M e τ T δ A k) (w v : W) :
    ∃ Y, MixedPulse p n e τ T A k w v Y := by
  let B := fun t y => rhsJac p n e t (scalarLift A t) (0,y) + pairDrive p n e τ A k w v t
  have hz : ContinuousOn (scalarLift A) (Icc τ T) :=
    ptFast.continuous.comp_continuousOn (flatLI.continuous.comp_continuousOn g.scalar.continuous)
  have hd : ContinuousOn (fun t => rhsJac p n e t (scalarLift A t)) (Icc τ T) :=
    fun t ht => ((h.rhs_smooth g.small (g.range (g.span ht)) n _).continuousAt_fderiv
      one_ne_zero).comp_continuousWithinAt (f := fun r => (r,scalarLift A r))
      (continuousWithinAt_id.prodMk_nhds (hz t ht))
  have hc : ContinuousOn (Function.uncurry B) (Icc τ T ×ˢ univ) :=
    ((hd.comp (continuousOn_fst (s := Icc τ T ×ˢ (univ : Set E))) fun _ hu => hu.1).clm_apply
      (continuousOn_const.prodMk continuousOn_snd)).add
        ((h.drive_cont g w v).comp continuousOn_fst (fun _ hu => hu.1))
  have hk (t : ℝ) (ht : t ∈ Icc τ T) (v w : E) :
      ‖B t v-B t w‖ ≤ forceLip p l b C * ‖v-w‖ := by
    dsimp only [B]
    rw [add_sub_add_right_eq_sub,← map_sub,Prod.mk_sub_mk,sub_self]
    exact h.lipschitz_field g.small (g.range (g.span ht)) n _ _
  obtain ⟨F,hF,hg⟩ := exists_duhamel p e g.endTime.1 hc h.lip_nonneg hk (pairStart p n k w v)
  exact ⟨_,duhamel_initial _ _ _ _ _,(evolution_of_duhamel p g.small.1.le g.endTime.1 hF
    (pairStart p n k w v)).change_source (fun r hr => hg r hr)⟩

end FoldManifolds
