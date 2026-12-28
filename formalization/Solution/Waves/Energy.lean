module
public import Solution.Waves.Damping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy bounds for a forced row and independence of distinct frequencies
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

theorem WaveCap.cross_term (h : |c| ≤ C) (a b : ℝ) :
    2*a*(c*b) ≤ C*(a^2+b^2) := by
  have hc := (abs_nonneg _).trans h
  have hu := le_abs_self (2*a*(c*b))
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hu
  nlinarith only [hu,mul_le_mul_of_nonneg_left h
    (show 0 ≤ 2*|a| *|b| by positivity),mul_nonneg hc (sq_nonneg (|a|-|b|)),
    congrArg (C*·) (sq_abs a),congrArg (C*·) (sq_abs b)]

theorem WaveCap.energy (h : WaveCap W₀ τ T C) (ht : t ∈ Icc τ T)
    (he : e ∈ Icc 0 1) (hL : 0 ≤ L) (a b c d : ℝ) :
    2*a*(W₀.fast L t a b+c) + 2*b*(W₀.slow e L t a b+d) ≤
      (4*C+1-2*e*L)*(a^2+b^2) + (c^2+d^2) := by
  obtain ⟨ha,hb,hc,hd⟩ := h.bound _ ht
  have hh (x : ℝ) (hx : |x| ≤ C) : |e*x| ≤ C := by
    rw [abs_mul,abs_of_nonneg he.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) he.2).trans hx
  unfold WaveMatrix.fast WaveMatrix.slow
  linarith only [cross_term ha a a,cross_term hb a b,cross_term (hh _ hc) b a,
    cross_term (hh _ hd) b b,sq_nonneg (a-c),sq_nonneg (b-d),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr he.2) hL) (sq_nonneg a)]

structure ForcedRow (W₀ : WaveMatrix) (e L τ T : ℝ) (φ ψ φ' ψ' : ℝ → ℝ) : Prop where
  fst : ContinuousOn φ (Icc τ T)
  snd : ContinuousOn ψ (Icc τ T)
  ode : ∀ t ∈ Ioo τ T, HasDerivAt φ (W₀.fast L t (φ t) (ψ t)+φ' t) t ∧
    HasDerivAt ψ (W₀.slow e L t (φ t) (ψ t)+ψ' t) t

theorem ForcedRow.energy (g : ForcedRow W₀ e L τ T φ ψ φ' ψ') (h : WaveCap W₀ τ T C)
    (he : e ∈ Icc 0 1) (hL : 0 ≤ L) (ht : t ∈ Ioo τ T) :
    ∃ D ≤ (4*C+1-2*e*L)*(φ t^2+ψ t^2)+(φ' t^2+ψ' t^2),
      HasDerivAt (fun t => φ t^2+ψ t^2) D t := by
  obtain ⟨ha,hb⟩ := g.ode _ ht
  refine ⟨_,h.energy (Ioo_subset_Icc_self ht) he hL _ _ _ _,?_⟩
  convert (ha.mul ha).add (hb.mul hb) using 1
  · ext; simp [sq]
  ring

theorem WaveEq.zero (g : WaveEq W₀ e L τ T φ ψ) (h : WaveCap W₀ τ T C)
    (he : e ∈ Icc 0 1) (hL : 0 ≤ L) (ha : φ τ = 0) (hb : ψ τ = 0)
    (ht : t ∈ Icc τ T) : φ t = 0 ∧ ψ t = 0 := by
  have hu : ForcedRow W₀ e L τ T φ ψ 0 0 :=
    ⟨g.fst,g.snd,fun t ht => by simpa using g.ode t ht⟩
  have hi := gronwall_of_deriv (k := 4*C+1-2*e*L) (x := fun t => φ t^2+ψ t^2)
    ((g.fst.pow 2).add (g.snd.pow 2))
    (fun s hs => by simpa using hu.energy h he hL hs) ht
  simp only [ha,hb,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add,mul_zero] at hi
  constructor <;> nlinarith [sq_nonneg (φ t),sq_nonneg (ψ t)]

theorem WaveEq.reduce (g : WaveEq W₀ e L τ T φ ψ) (g' : WaveEq W₀ e L τ T U₁ Z₁)
    (a : ℝ) : WaveEq W₀ e L τ T (fun t => φ t-a*U₁ t) (fun t => ψ t-a*Z₁ t) := by
  refine ⟨g.fst.sub (g'.fst.const_mul a),g.snd.sub (g'.snd.const_mul a),fun t ht => ?_⟩
  obtain ⟨hf,hs⟩ := g.ode _ ht
  obtain ⟨hf',hs'⟩ := g'.ode _ ht
  constructor
  · convert hf.sub (hf'.const_mul a) using 1
    unfold WaveMatrix.fast; ring
  convert hs.sub (hs'.const_mul a) using 1
  unfold WaveMatrix.slow; ring

theorem WaveEq.multiple (g : WaveEq W₀ e L τ T φ ψ) (g' : WaveEq W₀ e L τ T U₁ Z₁)
    (h : WaveCap W₀ τ T C) (he : e ∈ Icc 0 1) (hL : 0 ≤ L)
    (ha : φ τ = a*U₁ τ) (hb : ψ τ = a*Z₁ τ) (ht : t ∈ Icc τ T) :
    φ t = a*U₁ t ∧ ψ t = a*Z₁ t := by
  obtain ⟨hf,hs⟩ := (g.reduce g' a).zero h he hL (sub_eq_zero.mpr ha) (sub_eq_zero.mpr hb) ht
  exact ⟨sub_eq_zero.mp hf,sub_eq_zero.mp hs⟩

end FoldManifolds
