module
public import Solution.FixedChart.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local inversion of the entrance on the common fixed scale
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}
variable {C₀ C₁ η ζ E₁ c U : ℝ} {κ : ℕ → Critical} {ρ : ℝ}
variable {H₀ c₀ c₁ : ℝ}
namespace PricedCharts
variable (q : PricedCharts p l K b C M H a T c δ S)
  (hs : RootStability p d R)
include q hs

theorem budget_pos : 0 < entryBudget p l b C a R := by
  have := hs.entranceCost_pos q.force.toCutDomain
  have := q.cpos
  have := q.root.radius
  unfold entryBudget; positivity

theorem entry_bounds (he : e ∈ Ioc 0 S.ε₀) (hr : e ≤ p.r) (hj : (J p e:ℝ)⁻¹ ≤ e^2)
    (hu : entryBudget p l b C a R * e ≤ 1/4)
    (hz : (S.m e n).ψ (par 0 0) = pt (flat (ai p e)) (flat p.b)) :
    EntranceBounds p n (S.crit n) (S.m e n) (entryBudget p l b C a R * e) := by
  let G := entryError p n (S.crit n) (S.m e n)
  let D := entranceCost p l b C R
  have hf (w : W) (hw : ‖w‖ < p.r) : ContDiffAt ℝ 1 G w :=
    (q.recovery he n).entry_smooth (by linarith [q.root.radius])
  have hd (w : W) (hw : ‖w‖ < p.r) : ‖fderiv ℝ G w‖ ≤ D*e :=
    (q.recovery he n).entry_derivative hs hw (he.2.trans (q.small.2.le.trans (by norm_num)))
      hr hj (q.small_loss he)
  obtain ⟨h₀,h₁⟩ := entrance_at_zero (q.entrances n) hz
  refine ⟨q.root.radius,hu,(mul_pos (q.budget_pos hs) he.1).le,h₀,?_,hf,?_⟩
  · intro w hw
    have hh : ‖w‖ < 2*p.r := by linarith [hw.2,q.root.radius]
    have hh' := (q.plan _ he n).base_retained ((q.plan _ he n).entrance_mem hh).1
    rw [base,par_snd,par_fst,hw.1] at hh'
    exact clip_tail_fixed hh'.2
  · intro w hw
    have hb := (convex_ball (0:W) p.r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hf z (mem_ball_zero_iff.mp hz)).differentiableAt one_ne_zero)
      (fun z hz => hd z (mem_ball_zero_iff.mp hz))
      (mem_ball_self q.root.radius) (mem_ball_zero_iff.mpr hw)
    rw [sub_zero] at hb
    have h₀' : ‖G 0‖ ≤ a*e := h₁.trans_le (q.start _ he).2.1.2.1
    have ht := hb.trans (mul_le_mul_of_nonneg_left hw.le
      (mul_pos (hs.entranceCost_pos q.force.toCutDomain) he.1).le)
    refine (add_le_add ((norm_le_norm_sub_add (G w) (G 0)).trans (add_le_add ht h₀'))
      (hd w hw)).trans_eq ?_
    unfold D entryBudget; ring

end PricedCharts



theorem PricedCharts.ready (q : PricedCharts p l K b C M H a T c δ S)
    (hs : RootStability p d R) (he : e ∈ Ioc 0 S.ε₀) (hr : e ≤ p.r)
    (hj : (J p e:ℝ)⁻¹ ≤ e^2) (hu : entryBudget p l b C a R * e ≤ 1/4)
    (hz : (S.m e n).ψ (par 0 0) = pt (flat (ai p e)) (flat p.b))
    (ha : 2*entryBudget p l b C a R ≤ L)
    (hb : graphFactor p R * entryBudget p l b C a R ≤ L)
    (hl : (1+rootLip p)*(4/3) ≤ L) :
    EntranceReady p n e L (S.crit n) (S.m e n).ψ := by
  have hh := q.entry_bounds hs he hr hj hu hz
  obtain ⟨g,hg⟩ := hh.inverse
  refine ⟨g,fun f hf hfg ht => (hh.same_chart hf).graph (q.entrances n) hs ?_ he.1
    (fun w hw => (ht _ hw).1) ?_ ?_ ?_ hl⟩
  · unfold slowChange zEntry
    rw [hf,hfg]
    exact hg
  · intro x hx
    rw [hf]
    refine ((q.plan _ he n).observed (x := x)
      ⟨⟨hx.2.1,hx.2.2.trans (ht _ hx.1).2⟩,hx.1.1,?_⟩).1
    linarith [hx.1.2,q.root.radius]
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ha he.1.le
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb he.1.le

theorem FixedCharts.entry (q : FixedCharts p l K b C M H a T c δ S)
    (hB : 1 ≤ p.B)
    (hz : ∀ e ∈ Ioc 0 S.ε₀, ∀ n, (S.m e n).ψ (par 0 0) = pt (flat (ai p e)) (flat p.b)) :
    ∃ L > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n,
      EntranceReady p n e L (S.crit n) (S.m e n).ψ := by
  obtain ⟨d,R,h⟩ := q.large.stability
  have hs := h.reduce
  let B := entryBudget p l b C a R
  have hb : 0 < B := q.budget_pos hs
  let D := max (2*B) (graphFactor p R * B)
  refine ⟨max D ((1+rootLip p)*(4/3)),lt_of_lt_of_le
    ((show 0 < 2*B by positivity).trans_le (le_max_left _ _)) (le_max_left _ _),?_⟩
  filter_upwards [J_inv_small hB 2,Ioc_mem_nhdsGT q.small.1,Ioc_mem_nhdsGT q.root.radius,
    Ioc_mem_nhdsGT (by positivity : 0 < 1/4/B)] with e hj he hr hu n
  have hh : B*e ≤ 1/4 := by rw [mul_comm]; exact (le_div_iff₀ hb).mp hu.2
  exact q.ready hs he hr.2 hj hh (hz e he n) ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)



end FoldManifolds

