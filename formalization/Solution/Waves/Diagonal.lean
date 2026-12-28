module
public import Solution.Launch.Scalar
public import Solution.Curvature.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Row equations of first variations at a spatially constant solution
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

theorem plainSeed_derivative (hg : EntranceData p n k) (a : ℝ)
    (hw : ‖w‖ < 2*p.r) (v : W) :
    fderiv ℝ (plainSeed p n a k) w v =
      pt (fderiv ℝ (baseLift p n k) w v) (ext (clip n v)) :=
  pt_fderiv (((baseLift_smooth hg hw).differentiableAt one_ne_zero).hasFDerivAt.add_const
      (flat (a-ub p)))
    (extLI.toContinuousLinearMap.hasFDerivAt.comp w (clipCL n).hasFDerivAt) v

theorem RootDomain.seed_column (h : RootDomain p δ) (hg : EntranceData p n k) (a : ℝ)
    (v : W) (j : ℕ) :
    (fderiv ℝ (plainSeed p n a k) 0 v).fst j = rootSlope p j * ext (clip n v) j ∧
    (fderiv ℝ (plainSeed p n a k) 0 v).snd j = ext (clip n v) j := by
  rw [plainSeed_derivative hg a (by rw [norm_zero]; linarith [h.radius]),pt_fst,pt_snd]
  exact ⟨h.base_multiplier hg _ _,rfl⟩

theorem cutD_inside (hχ : Cutoff p.χ) (hd : 0 < p.d) (hz : ‖z‖ < p.d) (x : X) :
    fderiv ℝ (cut p) z x = x := by
  have hf : HasFDerivAt (cut p) (ContinuousLinearMap.id ℝ X) z := by
    refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with y hy
    exact cut_inside p hχ hd (le_of_lt hy)
  rw [hf.fderiv]; rfl

theorem ForceJets.jac_inside (h : ForceJets p l K b C M) (hf : ScalarBudget (l+2) b C R₁)
    (he : e ∈ Ioc 0 p.b) (ht : t ∈ stepInterval p e)
    (hx : ‖x.fst‖ < p.d) (hx' : ‖x.snd‖ < p.d) (y : E) :
    jac p R₁ e t x (0,y) =
      compositionD h.order h.length R₁ e (pt x.fst (flat (clock p e t) + x.snd)) y := by
  rw [h.jac_apply hf he ht,cutPoint,cut_inside p h.cutoff h.scale hx.le,
    cut_inside p h.cutoff h.scale hx'.le,cutDiff,cutD_inside h.cutoff h.scale hx,
    cutD_inside h.cutoff h.scale hx',mul_zero,flat_zero,zero_add]
  rfl

def rowPoint (p : Data) (A : ℝ → ℝ) (e t : ℝ) := (A t,clock p e t,e)

structure WaveMatrix where
  a : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ
  d : ℝ → ℝ

def waveMatrix (p : Data) (A : ℝ → ℝ) (e : ℝ) : WaveMatrix :=
  ⟨fun t => partialScalar p.R.f eU (rowPoint p A e t),
   fun t => partialScalar p.R.f eV (rowPoint p A e t),
   fun t => partialScalar p.R.g eU (rowPoint p A e t),
   fun t => partialScalar p.R.g eV (rowPoint p A e t)⟩

variable {W₀ : WaveMatrix}

theorem ForceJets.jac_scalar (h : ForceJets p l K b C M) (hf : ScalarBudget (l+2) b C R₁)
    (he : e ∈ Ioc 0 p.b) (ht : t ∈ stepInterval p e) (ha : |A t| < p.d)
    (y : E) (j : ℕ) :
    jac p R₁ e t (scalarLift A t) (0,y) j =
      partialScalar R₁ eU (rowPoint p A e t) * y.fst j +
      partialScalar R₁ eV (rowPoint p A e t) * y.snd j := by
  have hx : ‖(scalarLift A t).fst‖ < p.d := by rw [scalarLift,pt_fst,norm_flat]; exact ha
  have hy : ‖(scalarLift A t).snd‖ < p.d := by rw [scalarLift,pt_snd,norm_zero]; exact h.scale
  rw [h.jac_inside hf he ht hx hy,scalarLift,pt_fst,pt_snd,add_zero,compositionD_flat]
  simp only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]; rfl

def WaveMatrix.fast (W₀ : WaveMatrix) (L t x y : ℝ) :=
  -L*x + (W₀.a t*x+W₀.b t*y)

def WaveMatrix.slow (W₀ : WaveMatrix) (e L t x y : ℝ) :=
  -(e*L)*y + e*(W₀.c t*x+W₀.d t*y)

structure WaveEq (W₀ : WaveMatrix) (e L τ T : ℝ) (φ ψ : ℝ → ℝ) : Prop where
  fst : ContinuousOn φ (Icc τ T)
  snd : ContinuousOn ψ (Icc τ T)
  ode : ∀ t ∈ Ioo τ T, HasDerivAt φ (W₀.fast L t (φ t) (ψ t)) t ∧
    HasDerivAt ψ (W₀.slow e L t (φ t) (ψ t)) t

theorem Pulse.wave (hV : Pulse p n e τ Y 0 V)
    (h : ForceJets p l K b C M) (d : LaunchTime p e τ)
    (hT : T ≤ last p e) (hY : EqOn Y (scalarLift A) (Icc τ T))
    (ha : ∀ t ∈ Icc τ T, |A t| < p.d) (hj : 0 < j) (hk : keeps n j) :
    WaveEq (waveMatrix p A e) e (μ p j) τ T (fun t => (V t).fst j) (fun t => (V t).snd j) := by
  have hc := hV.cont.mono (Icc_subset_Icc_right hT)
  refine ⟨(fastRow j).continuous.comp_continuousOn hc,
    (slowRow j).continuous.comp_continuousOn hc,fun t ht => ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  have ht'' := d.range (Icc_subset_Icc_right hT ht')
  have hi := Evolution.ode hV (Ioo_subset_Ioo_right hT ht) j
  rw [h.rhs_apply d.small ht'',hY ht',pt_fst,pt_snd,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,Q_apply,ite_eq_right hj.ne',P_apply,P_apply,ite_eq_left hk,ite_eq_left hk,
    h.jac_scalar h.extra.scalar.1 d.small ht'' (ha t ht'),
    h.jac_scalar h.extra.scalar.2 d.small ht'' (ha t ht')] at hi
  exact hi

end FoldManifolds
