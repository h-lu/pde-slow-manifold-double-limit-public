module
public import Solution.Curvature.Signal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform lower bound for one low row of the three-sample signal
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {j n k l i m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y x' y' : X} {F : Scalar} {Y Z : Path} {w w' v₀ v₁ : E}
  {φ ψ χ : ℝ → ℝ} {Δ T h₀ D₃ H₁ D₄ α β γ ξ B₀ C₀ E₀ R₀ R₁ : ℝ}
  {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {w₀ w₁ w₂ : W}
  {S : Family} {m₀ : Frame} {k₀ : Critical}

theorem signal_error (m : ForceJets p l K b C M) (hd : 0 < d)
    (hx : pt x y ∈ fieldRegion K b 0)
    (hw : ∀ σ ∈ Icc (1/2) 1, oscillating x' y j d σ ∈ fieldRegion K b 0)
    (hh : K*‖x'-x‖ ≤ r) (hr : 2*d ≤ r) (k : ℕ) :
    |scalarMode p (signal p x' y j d) k -
      (crest p j d^2/16) * scalarMode p (fun s => curvature p x y s*basis p j s^2) k| ≤
        2*(crest p j d^2*(C*r)) := by
  have hc := m.curve_cont hx
  have hi (σ) (hσ : σ ∈ Icc (1/2) 1) := m.sample_cont (hw σ hσ)
  have hf : Continuous (signal p x' y j d) :=
    (hi 1 (by norm_num)).sub (hi (3/4) (by norm_num)) |>.sub
      ((hi (3/4) (by norm_num)).sub (hi (1/2) (by norm_num)))
  have hh' : Continuous (fun s => curvature p x y s*basis p j s^2) :=
    hc.fun_mul ((continuous_basis p j).pow 2)
  rw [← scalarMode_mul,← scalarMode_sub p m.length hf.continuousOn
    (hh'.const_mul _).continuousOn]
  exact scalarMode_bound m.length (signal_point m hd hx hw hh hr) _

def CurvatureTest (p : Data) (K b r c : ℝ) (x y : X) (k n : ℕ) :=
  ∀ j ≥ n, ∀ d > 0, 2*d ≤ r → ∀ x' : X, K*‖x'-x‖ ≤ r →
    (∀ σ ∈ Icc (1/2) 1, oscillating x' y j d σ ∈ fieldRegion K b 0) →
    c*crest p j d^2 ≤ |scalarMode p (signal p x' y j d) k|

theorem ForceJets.detect (m : ForceJets p l K b C M) (hx : pt x y ∈ fieldRegion K b 0)
    (hn : iteratedDeriv 2 (fun v => p.R.f (FoldManifolds.field p x (-p.L/2),v,0))
      (FoldManifolds.field p y (-p.L/2)) ≠ 0) :
    ∃ r > 0, ∃ c > 0, ∃ k n, CurvatureTest p K b r c x y k n := by
  have hc := m.curve_cont hx
  have he := verticalSecond_eq (m.budget.scalar.1.2 _ ((fieldRegion_box hx).mem m.alg (-p.L/2))).1
  simp only [pt_fst,pt_snd] at he
  rw [he] at hn
  obtain ⟨k,hk⟩ := detect_endpoint m.length hc hn
  let a := |scalarMode p (curvature p x y) k|
  have ha : 0 < a := abs_pos.mpr hk
  obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (tiny_mul C (by positivity : 0 < a/128))).exists
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((cosine_average m.length hc k).abs.eventually
    (lt_mem_nhds (half_lt_self ha)))
  refine ⟨r,hr,a/64,by positivity,k,N,fun j hj d hd hd' y' hy hw => ?_⟩
  have hi := signal_error m hd hx hw hy hd' k
  have hl := abs_sub_abs_le_abs_sub
    (crest p j d^2/16 * scalarMode p (fun s => curvature p x y s*basis p j s^2) k)
    (scalarMode p (signal p y' y j d) k)
  rw [abs_sub_comm _ (scalarMode _ (signal _ _ _ _ _) _),abs_mul,abs_of_nonneg (by positivity :
    0 ≤ crest p j d^2/16)] at hl
  linarith only [hi,hl,mul_le_mul_of_nonneg_left (hN j hj).le (sq_nonneg (crest p j d)),
    mul_le_mul_of_nonneg_left hr'.le (sq_nonneg (crest p j d))]

end FoldManifolds
