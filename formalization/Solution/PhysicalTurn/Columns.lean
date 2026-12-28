module
public import Solution.PhysicalTurn.Link
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transport of a tilted leaf and an unchanged time column
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {u₀ u₁ : W} {σ χ γ r₀ r₁ : ℝ}

structure TurnWindow (p : Data) (l : ℕ) (b C δ e E₀ a : ℝ) : Prop where
  small : a ∈ Ioc 0 (1/4)
  shift : rootRate p e (forceLip p l b C)*(2*a) ≤ 1
  speed : (2+3*lateMove p l b C δ e)*a ≤ e^2/32
  width : moveCost (forceLip p l b C)*a*unitPrice e E₀ ≤ e/32
  final : 20*e^9 ≤ e/32

namespace HeatFamily
variable (h : HeatFamily p l K b C M δ N e H S)
  (h₀ : MatchedLabels p n e u u') (hm : m = n ∨ m = pde)
  (hr : HighRank p (d*2) U) (hd : 1/(n:ℝ)^d ≤ p.r)
  (ha : TurnWindow p l b C δ e E₀ a) (ht : t ∈ Ico 1 (last p e))
  (hs : s ∈ Ico 1 (last p e)) (hΔ : |s-t| ≤ a^2)
  (hp : HeatBasis p n e E₀ (S.A e) (S.crit n) s u P)
  (hq : HeatBasis p m e E₀ (S.A e) (S.crit m) t u' Q)
include h h₀ hm hr hd ha ht hs hΔ hp hq

theorem clock_error
    (hc : sameCost p l b C M N e (U e)*(1/(n:ℝ)^d+‖u-u'‖) ≤ a^3) (u₀ : W) :
    ‖bentMap p n e (S.A e) (S.crit n) u u₀ s P (par 1 0)-Q (par 1 0)‖ ≤ e^2/32 := by
  have g := (h.data n).data
  have hv : u ∈ ballN n (2*p.r) :=
    ⟨clip_low h₀.ge h₀.low,by linarith [h₀.left,g.root.radius]⟩
  have hw : u' ∈ ballN m (2*p.r) :=
    ⟨h₀.keep hm h₀.low',by linarith [h₀.right,g.root.radius]⟩
  rw [bentMap_time,hp.time,hq.time,add_sub_add_right_eq_sub]
  exact ((g.start (h.data n).entrance hv h₀.low).two_times
    (g.start (h.data m).entrance hw h₀.low') g.force g.root.toRootDomain ha.small ht hs hΔ
    (fun _ hx => (h.edges h₀ hm hr hd hx).1.trans hc)).trans ha.speed

omit h₀ in
theorem leaf_error (h₁ : MatchedLabels p n e u₀ u') (x : D) :
    ‖bentMap p n e (S.A e) (S.crit n) u u₀ s P (par 0 x.snd)-Q (par 0 x.snd)‖ ≤
      sameCost p l b C M N e (U e)*(1/(n:ℝ)^d+‖u₀-u'‖)*‖low p e x.snd‖ +
      e/32*‖Q x‖ := by
  have g := (h.data n).data
  have hpast := (past_bounds p g.force.order e).2.le
  have hw : u' ∈ ballN m (2*p.r) :=
    ⟨h₁.keep hm h₁.low',by linarith [h₁.right,g.root.radius]⟩
  have hv := low_idem p e x.snd
  obtain ⟨F,hF⟩ := (h.data m).motion hw h₁.low' (h₁.keep hm hv) hv
  have hh := hF.shift ht hs ⟨ha.small.1,by linarith [ha.small.2]⟩ hpast ha.shift hΔ
  have hi : s ∈ stepInterval p e := ⟨hpast.trans (zero_le_one.trans hs.1),hs.2.le⟩
  rw [hp.bent_label,hq.leaf,add_sub_add_right_eq_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (rootCol p m e (S.A e) (S.crit m) s u' (low p e x.snd)) _).trans
    (add_le_add ((h.edges h₁ hm hr hd hi).2 _ hv) (hh.trans ?_))
  have hL := g.force.lip_nonneg
  have hA := ha.small.1
  refine (mul_le_mul_of_nonneg_left (hq.pulse_width x) (by unfold moveCost; positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ha.width (norm_nonneg _)

end HeatFamily

end FoldManifolds

