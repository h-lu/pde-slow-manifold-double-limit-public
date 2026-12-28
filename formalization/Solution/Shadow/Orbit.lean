module
public import Solution.Shadow.Undo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reconstruction of the second path with the original cutoff and rank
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

theorem evolution_pair (hr : ∀ t ∈ Icc 0 T, retained n (Y t))
    (hf : Diffusion (μ p) 0 T (fun t => (Y t).fst) (fun t => (F t).fst))
    (hg : Diffusion (fun j => e*μ p j) 0 T (fun t => (Y t).snd) (fun t => (F t).snd)) :
    Evolution p n e 0 T Y F :=
  evolution_of_ode hf.order (pt_continuousOn hf.cont hg.cont) (pt_continuousOn hf.load hg.load)
    hr (fun t ht j => ⟨hf.ode t ht j,hg.ode t ht j⟩)

theorem offset_evolution
    (hf : Diffusion (fun j => μ p j+L) 0 T (fun t => (Z t).fst)
      (fun t => (offsetLoad p n e L Y t (Z t)).fst))
    (hg : Diffusion (fun j => e*μ p j) 0 T (fun t => (Z t).snd)
      (fun t => (offsetLoad p n e L Y t (Z t)).snd))
    (hz : ∀ t ∈ Icc 0 T, fluc n (Z t)) :
    Evolution p n e 0 T Z (evalForce p n e Y - evalForce p n e (Y-Z)) := by
  apply evolution_pair (fun t ht => (hz t ht).1)
  · have hh := hf.shift_rate (-L)
    simp only [add_neg_cancel_right] at hh
    apply hh.load_eq
    intro t ht
    simp only [offsetLoad,WithLp.add_fst,pt_fst,(hz t ht).1.1,neg_smul,add_neg_cancel_right]
    rfl
  · apply hg.load_eq
    intro t ht
    simp only [offsetLoad,WithLp.add_snd,pt_snd,add_zero]
    rfl

theorem WeightedCorrection.orbit
    (q : WeightedCorrection p n e a L N α T R (adjustedLoad σ α (offsetLoad p n e L Y))
      (adjustedInput σ I) V)
    (hs : 0 < σ) (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (ht : Icc 0 T ⊆ stepInterval p e) (hY : Extended p n e 0 T Y) :
    Extended p n e 0 T (Y-correctionPath σ α V) := by
  let Z := correctionPath σ α V
  have hv : Evolution p n e 0 T Z (evalForce p n e Y - evalForce p n e (Y-Z)) :=
    offset_evolution q.fast_path (q.slow_path hs) (fun _ ht => q.fluc_path ht)
  have hY' : Evolution p n e 0 T Y (evalForce p n e Y) := hY.evolution
  have hh := hY'.difference hv
  rw [sub_sub_cancel] at hh
  exact ⟨_,hh,fun t h' => ⟨(hY.fluc h').sub (q.fluc_path h'),
    cutForce_rhs (h.regular he (ht h') _) _⟩⟩

def ShadowProblem (p : Data) (n : ℕ) (e a L N α T R σ : ℝ) (Y : Path) (I : X → X) :=
  ShadowData p e a L N α T R (adjustedLoad σ α (offsetLoad p n e L Y)) (adjustedInput σ I)

structure ShadowOrbit (p : Data) (n : ℕ) (e a L N α T : ℝ) (Y : Path) (I : X → X)
    (Z : Path) : Prop where
  solves : Extended p n e 0 T Z
  input : (Y 0-Z 0).fst = I (Y 0-Z 0).snd
  dist : ∀ t ∈ Icc 0 T, ‖Y t-Z t‖ ≤ 2*Real.exp (-α*t)*(L/a*‖I 0‖)
  slow : ‖(Y 0-Z 0).snd‖ ≤ shadowFactor p a N * Real.sqrt e * (L/a*‖I 0‖)

theorem ShadowProblem.solve (q : ShadowProblem p n e a L N α T R σ Y I)
    (hI : ‖I 0‖ ≤ a/L*R) (hi : ∀ x, P n (I x) = I x)
    (hs : σ ∈ Ioc 0 1) (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (ht : Icc 0 T ⊆ stepInterval p e) (hY : Extended p n e 0 T Y) :
    ∃ Z, ShadowOrbit p n e a L N α T Y I Z := by
  unfold ShadowProblem at q
  obtain ⟨V,hV⟩ := q.correction (n := n) (by simpa only [adjustedInput,smul_zero] using hI)
    (fun x => hi _) (fun t _ x => packTrack_fluc (offsetLoad_fluc _ _ _ _ _ _ _) _ _ _)
  refine ⟨_,hV.orbit hs.1 h he ht hY,?_,fun t ht' => ?_,?_⟩
  · rw [Pi.sub_apply,sub_sub_cancel]; exact hV.first
  · rw [Pi.sub_apply,sub_sub_cancel]; exact hV.size_pair hs ht'
  · rw [Pi.sub_apply,sub_sub_cancel]; exact hV.slow_start hs

end FoldManifolds
