module
public import Solution.Tangent.Entrance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projection and inverse convergence from matching the physical hit points
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {S : Family} {n : ℕ} {m : Frame} {α e c K : ℝ} {w : W}

def atHit (n : ℕ) (m : Frame) (w : W) (α : ℝ) : E :=
  m.ψ (current n m w α)

theorem Physical.hit_mem (h : Physical p n m) (hw : ‖w‖ ≤ p.r/4) (ha : α ∈ Icc 0 p.ρ) :
    current n m w α ∈ domain p n m.τ := (h w hw α ha).2.2.2.2.2.2.1

theorem Physical.lift_hit (h : Physical p n m) (hw : ‖w‖ ≤ p.r/4) (ha : α ∈ Icc 0 p.ρ) :
    lift n m.ψ (current n m w α) = atHit n m w α :=
  lift_active m.ψ (h.hit_mem hw ha).1.1

theorem Physical.current_strip (h : Physical p n m) (hl : LocalPassage p n e c m)
    (hw : ‖w‖ ≤ p.r/4) (ha : α ∈ Icc 0 p.ρ) :
    current n m w α ∈ strip (horizon p e) p.r := by
  have hx := h.hit_mem hw ha
  exact ⟨(hl.in_strip hx).1,hx.1.2⟩

/-- Matching at a fixed parameter uses the actual time and transported label. -/
def HitMatch (p : Data) (S : Family) (e : ℝ) :=
  ∀ δ > 0, ∀ᶠ n in atTop, ∀ α ∈ Icc 0 p.ρ, ∀ w : W, ‖w‖ ≤ p.r/4 →
    ‖atHit n (S.m e n) w α - atHit pde (S.m e pde) w α‖ < δ

variable (h : UniformCharts (fun n => lift n (S.m e n).ψ) K (strip (horizon p e) (2*p.r)))
  (hk : 0 < K) (hl : ∀ n, LocalPassage p n e c (S.m e n))
  (hp : ∀ n, Physical p n (S.m e n)) (hr : 0 < p.r) (hm : HitMatch p S e)

include h hk hl hp hm in
theorem HitMatch.coordinates :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ α ∈ Icc 0 p.ρ, ∀ w : W, ‖w‖ ≤ p.r/4 →
      ‖current n (S.m e n) w α - current pde (S.m e pde) w α‖ < δ := by
  intro δ hδ
  let η := δ/(2*K)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.2.1 η hη,hm η hη] with n hn hn' α ha w hw
  let x := current n (S.m e n) w α
  let y := current pde (S.m e pde) w α
  let g := fun k => lift k (S.m e k).ψ
  have hx := (hl n).in_strip ((hp n).hit_mem hw ha)
  have hy := (hl pde).in_strip ((hp pde).hit_mem hw ha)
  have hd : ‖g pde x - g n x‖ < η := by rw [← dist_eq_norm]; exact hn x hx
  have hd' : ‖g n x - g pde y‖ < η := by
    rw [show g n x = _ from (hp n).lift_hit hw ha,
      show g pde y = _ from (hp pde).lift_hit hw ha]
    exact hn' _ ha _ hw
  apply ((h.1 pde).1 x hx y hy).1.trans_lt
  have hv : ‖g pde x - g pde y‖ < 2 * η :=
    (norm_sub_le_norm_sub_add_norm_sub _ (g n x) _).trans_lt (by linarith)
  exact (mul_lt_mul_of_pos_left hv hk).trans_eq
    (by unfold η; rw [← mul_assoc,mul_comm K,mul_div_cancel₀ _ (by positivity)])

include h hk hl hp hr hm in
theorem HitMatch.columns_limit :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ α ∈ Icc 0 p.ρ, ∀ w : W, ‖w‖ ≤ p.r/4 →
      ‖columns n (S.m e n) w α - columns pde (S.m e pde) w α‖ < δ := by
  intro δ hδ
  have hu := h.uniform_deriv (show p.r < 2*p.r by linarith)
  obtain ⟨ρ,hρ,hu'⟩ := Metric.uniformContinuousOn_iff.mp hu (δ/2) (half_pos hδ)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.2.2.1 (δ/2) (half_pos hδ),
    HitMatch.coordinates h hk hl hp hm ρ hρ] with n hn hn' α ha w hw
  let x := current n (S.m e n) w α
  let y := current pde (S.m e pde) w α
  let A := fun k => fderiv ℝ (lift k (S.m e k).ψ)
  have hx := (hp n).current_strip (hl n) hw ha
  have hy := (hp pde).current_strip (hl pde) hw ha
  have hd : dist (A n x) (A pde x) < δ/2 := by
    rw [dist_comm]; exact hn x ((hl n).in_strip ((hp n).hit_mem hw ha))
  have hd' : dist (A pde x) (A pde y) < δ/2 :=
    hu' _ hx _ hy (by rw [dist_eq_norm]; exact hn' α ha w hw)
  rw [← dist_eq_norm]
  exact (dist_triangle (A n x) (A pde x) (A pde y)).trans_lt (by linarith)

include h hk hl hp hr hm in
theorem HitMatch.operators :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ α ∈ Icc 0 p.ρ, ∀ w : W, ‖w‖ ≤ p.r/4 →
      discrepancy S .gap e n α w < δ ∧
      ‖dagger (columns n (S.m e n) w α) - dagger (columns pde (S.m e pde) w α)‖ < δ := by
  intro δ hδ
  filter_upwards [HitMatch.columns_limit h hk hl hp hr hm (δ / (2*(K+1)^2)) (by positivity)]
    with n hn α ha w hw
  have hd (k : ℕ) : ‖dagger (columns k (S.m e k) w α)‖ ≤ K :=
    ((h.1 k).2 _ ((hl k).in_strip ((hp k).hit_mem hw ha))).2.2.2
  exact ((hp n).split hw ha).perturbation ((hp pde).split hw ha) hk (hd n) (hd pde) (hn α ha w hw)


end FoldManifolds
