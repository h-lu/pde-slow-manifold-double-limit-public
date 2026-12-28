module
public import Solution.Initial.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A witness in any prepared collection of initial trajectories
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

def CoversStrip (q : PreparedModel p) (R₀ A e : ℝ) (V : Set E) :=
  ∀ w₀ ∈ ballN pde (R₀/2), ∃ Y u a r, MovingFields p pde q.l q.K q.b q.C e u r a Y ∧
    1 ≤ u ∧ (Y 0).snd = atBase p w₀ ∧ ‖(Y 0).fst-baseField p (q.κ pde) w₀‖ ≤ A*e ∧
    MapsTo Y (Icc 0 1) V

def HasFeet (q : PreparedModel p) (Z : Set E) := ∀ w ∈ Z, ∃ v, EllipticFoot q w v

def LowerPoint (p : Data) (V Z : Set E) (δ : ℝ) :=
  ∃ w ∈ V, ∀ v ∈ Z, δ ≤ ‖obs p (-p.h) (w-v)‖

theorem MovingFields.quiet {V Z : Set E}
    (h : MovingFields p pde q.l q.K q.b q.C e u r a Y) (hu : 1 ≤ u)
    (hv : MapsTo Y (Icc 0 1) V) (hz : HasFeet q Z)
    (he : e ≤ p.b/4) (hδ : δ ≤ p.b/4) (hl : ¬ LowerPoint p V Z δ) :
    Quiet p q.K q.b e (compositionBound p q.b q.C q.l*e+
      (2+compositionLip p q.b q.C q.l)*δ) Y := by
  have hab : e ∈ Icc 0 p.b := ⟨h.rate.le,by linarith [h.rate]⟩
  refine ⟨hab,fun t ht => h.region _ (Icc_subset_Icc_right hu ht),
    h.heat_fast.restrict le_rfl zero_le_one hu,fun t ht => ?_⟩
  have hi := Icc_subset_Icc_right hu ht
  obtain ⟨w,hw,hw'⟩ : ∃ w ∈ Z, ‖obs p (-p.h) (Y t-w)‖ < δ := by
    by_contra! hh
    exact hl ⟨_,hv ht,hh⟩
  obtain ⟨v,hv⟩ := hz _ hw
  have hm := (observed_slow (by linarith [q.domain.order] : -p.h ≤ p.h) _ _).trans hw'.le
  rw [h.clock _ hi,FoldManifolds.clock] at hm
  have hs := hv.initial (by linarith only [he,hδ,(abs_le.mp hm).2,mul_le_of_le_one_right h.rate.le ht.2])
  subst w
  exact q.domain.weak_near hab (h.region _ hi) hv.region hv.elliptic hw'.le

theorem InitialWave.lower (v : InitialWave q R₀) (hh : p.h < 1) (A : ℝ) :
    ∃ c > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ V Z, CoversStrip q R₀ A e V → HasFeet q Z →
      LowerPoint p V Z (c*e^p.h) := by
  let L := compositionLip p q.b q.C q.l
  let H := compositionBound p q.b q.C q.l
  let W := coolingPrice p q.l q.b q.C v.y
  obtain ⟨η,hη,hc⟩ := v.test.conflict q.domain v.price v.samplesCost
  have hd := v.strength_pos
  obtain ⟨c,hc₁,hc₂⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin).and
    (tiny_mul (2+L) (half_pos (mul_pos hη hd)))).exists
  have hb := q.domain.entry
  have ht : Tendsto (fun e : ℝ => c*e^p.h) (𝓝[>] 0) (𝓝 0) := by
    have hp : 0 < p.h := by linarith [q.domain.order]
    simpa only [ContinuousWithinAt,id_eq,Real.zero_rpow hp.ne',mul_zero] using
      ((continuousAt_id.rpow_const (Or.inr hp.le) :
        ContinuousAt (fun x : ℝ => x^p.h) 0).continuousWithinAt (s := Ioi 0)).const_mul c
  refine ⟨c,hc₁,?_⟩
  filter_upwards [frequency_window q.domain.length v.n, Ioc_mem_nhdsGT (show 0 < p.b/4 by positivity),
    linear_below_power hh (mul_pos (lt_min hη one_pos) hd) W,
    linear_below_power hh (half_pos (mul_pos hη hd)) H,
    linear_below_power hh (mul_pos hη hd) 1, tiny_mul (q.K*A) (half_pos v.room_pos),
    ht.eventually (eventually_le_nhds (by positivity : 0 < p.b/4))]
      with e hj he hW hH h₁ h₂ h₃ V Z hv hz
  obtain ⟨j,hj,hj',hμ,hq⟩ := hj
  have h₄ : v.strength*e^p.h ≤ crest p j v.amplitude^2 :=
    crest_comparison q.domain.order he.1 hq _
  obtain ⟨Y,u,a,r,hy,hu,hs,hi,hv'⟩ := hv _ (v.label_mem j)
  by_contra hl
  have h₅ := hy.quiet hu hv' hz he.2 h₃ hl
  rw [mul_assoc] at hW h₁
  refine hc j hj v.amplitude v.positive v.step (v.close_start hi h₂)
    (fun σ hσ => v.mix (hy.region 0 ⟨le_rfl,zero_le_one.trans hu⟩) hσ j)
    (v.samples hy hu hs hj' hμ (hW.trans (mul_le_mul_of_nonneg_left h₄ (le_min hη.le zero_le_one))))
    ((one_mul _).ge.trans (h₁.trans (mul_le_mul_of_nonneg_left h₄ hη.le))) ?_ h₅
  change H*e+(2+L)*(c*e^p.h) ≤ _
  have hp := Real.rpow_pos_of_pos he.1 p.h
  linarith only [hH,mul_le_mul_of_nonneg_right hc₂.le hp.le,mul_le_mul_of_nonneg_left h₄ hη.le]

end FoldManifolds
