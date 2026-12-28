module
public import Solution.Tangent.Matching
public import Solution.Window.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The iterated tangent limits and the low-plane test
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {S : Family} {V : ℝ → Set W} {A B : Col} {n : ℕ}
  {e R δ : ℝ}

theorem gap_lower_from_test {x : E} (hx : ‖x‖ = 1) :
    1 - ‖proj A x‖ - ‖x - proj B x‖ ≤ ‖proj A - proj B‖ := by
  have h := (proj A - proj B).le_opNorm x
  rw [sub_apply,hx,mul_one,norm_sub_rev] at h
  have h' := norm_le_norm_sub_add x (proj B x)
  rw [hx] at h'
  linarith [norm_le_norm_sub_add (proj B x) (proj A x)]

/-- A unit vector almost normal to the finite plane and almost in the PDE plane. -/
def turns (A B : Col) (δ : ℝ) :=
  ∃ x, ‖x‖ = 1 ∧ ‖proj A x‖ + ‖x - proj B x‖ < δ

theorem turns.gap_lower (h : turns A B δ) : 1-δ < ‖proj A - proj B‖ := by
  obtain ⟨x,hx,ht⟩ := h
  linarith [gap_lower_from_test (A := A) (B := B) hx]

def LowTurn (p : Data) (S : Family) (V : ℝ → Set W) :=
  ∀ δ > 0, ∀ᶠ e in 𝓝[>] 0, ∀ n ∈ Ioo 0 (J p e), ∀ α ∈ Icc 0 p.ρ, ∃ w ∈ V e,
    turns (columns n (S.m e n) w α) (columns pde (S.m e pde) w α) δ

theorem LowTurn.mono {V' : ℝ → Set W} (h : LowTurn p S V) (hv : ∀ e, V e ⊆ V' e) :
    LowTurn p S V' := by
  intro δ hd
  filter_upwards [h δ hd] with e he n hn α ha
  obtain ⟨w,hw,hx⟩ := he n hn α ha
  exact ⟨w,hv e hw,hx⟩

theorem LowTurn.uniform (h : LowTurn p S V) (hs : ScoreBounds p S) (h₀ : 0 < S.ε₀)
    (hv : ∀ e, V e ⊆ closedBall 0 (p.r/4)) :
    ∀ δ > 0, ∀ᶠ e in 𝓝[>] 0, ∀ n ∈ Ioo 0 (J p e), ∀ α ∈ Icc 0 p.ρ,
      |worst S .gap e n α (V e) - 1| < δ := by
  intro δ hd
  filter_upwards [h δ hd,Ioc_mem_nhdsGT h₀] with e he he' n hn α ha
  obtain ⟨w,hw,hx⟩ := he n hn α ha
  have hl : 1-δ < discrepancy S .gap e n α w := hx.gap_lower
  have hu : worst S .gap e n α (V e) ≤ 1 := hs.worst_gap_le he' ha (hv e)
  rw [abs_lt]
  constructor <;> linarith [hl.trans_le (hs.le_worst he' ha (hv e) hw)]

theorem iterated_of_uniform (hB : 0 < p.B) (h₀ : 0 < S.ε₀)
    (hi : ∀ e ∈ Ioc 0 S.ε₀, TendstoUniformlyOn (fun n α => worst S .gap e n α (V e))
      (fun _ => 0) atTop (Icc 0 p.ρ))
    (hj : ∀ δ > 0, ∀ᶠ e in 𝓝[>] 0, ∀ n ∈ Ioo 0 (J p e), ∀ α ∈ Icc 0 p.ρ,
      |worst S .gap e n α (V e) - 1| < δ) :
    IteratedGap p S V := by
  have hl (n : ℕ) (hn : 0 < n) : TendstoUniformlyOn
      (fun e α => worst S .gap e n α (V e)) (fun _ => 1) (𝓝[>] 0) (Icc 0 p.ρ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hd
    filter_upwards [hj δ hd,(J_tendsto p hB).eventually (eventually_gt_atTop n)]
      with e he he' α ha
    rw [dist_comm,Real.dist_eq]
    exact he n ⟨hn,he'⟩ α ha
  refine ⟨hi,hl,?_,?_,hj⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro δ hd
    filter_upwards [Ioc_mem_nhdsGT h₀] with e he α ha
    rw [((hi e he).tendsto_at ha).limUnder_eq,dist_self]
    exact hd
  · rw [Metric.tendstoUniformlyOn_iff]
    intro δ hd
    filter_upwards [eventually_gt_atTop 0] with n hn α ha
    rw [((hl n hn).tendsto_at ha).limUnder_eq,dist_self]
    exact hd

theorem partC_from_matching (hB : 0 < p.B) (hr : 0 < p.r) (h₀ : 0 < S.ε₀)
    (hf : ∀ e ∈ Ioc 0 S.ε₀, FixedParameter p S e)
    (hl : ∀ e ∈ Ioc 0 S.ε₀, ∃ c, ∀ n, LocalPassage p n e c (S.m e n))
    (hp : ∀ e ∈ Ioc 0 S.ε₀, ∀ n, Physical p n (S.m e n))
    (hm : ∀ e ∈ Ioc 0 S.ε₀, HitMatch p S e)
    (ht : ∀ R ∈ Ioc 0 (p.r/4), ∀ c, Widths c → LowTurn p S (boxInputs p R c)) :
    PartC p S := by
  have hs := scores_of_physical hp
  have hv (e : ℝ) (he : e ∈ Ioc 0 S.ε₀) :
      ∀ δ > 0, ∀ᶠ n in atTop, ∀ α ∈ Icc 0 p.ρ, ∀ w : W, ‖w‖ ≤ p.r/4 →
        discrepancy S .gap e n α w < δ ∧
        ‖dagger (columns n (S.m e n) w α) - dagger (columns pde (S.m e pde) w α)‖ < δ := by
    obtain ⟨_,hk,_,hu,_⟩ := hf e he
    obtain ⟨_,hl'⟩ := hl e he
    exact HitMatch.operators hu hk hl' (hp e he) hr (hm e he)
  have hi (V : ℝ → Set W) (hv' : ∀ e, V e ⊆ closedBall 0 (p.r/4)) (h : LowTurn p S V) :
      IteratedGap p S V := by
    refine iterated_of_uniform hB h₀ ?_ (h.uniform hs h₀ hv')
    intro e he
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hd
    filter_upwards [hv e he (δ/2) (half_pos hd)] with n hn α ha
    rw [dist_zero_left,Real.norm_eq_abs,abs_of_nonneg (worst_nonneg _ _ _ _ _ _)]
    exact (worst_le (half_pos hd).le (fun w hw =>
      (hn _ ha _ (mem_closedBall_zero_iff.mp (hv' _ hw))).1.le)).trans_lt (half_lt_self hd)
  refine ⟨hs,fun e he => ⟨hp e he,fun δ hd => (hv e he δ hd).mono fun _ hn α ha w hw =>
    (hn α ha w hw).2⟩,?_⟩
  intro R hR
  have hb (c : ℕ → ℝ) (e : ℝ) : boxInputs p R c e ⊆ closedBall 0 R :=
    fun _ hw => mem_closedBall_zero_iff.mpr hw.1
  have hc : Widths (fun _ => 1) := by
    refine ⟨fun _ _ => zero_lt_one,?_⟩
    simp
  exact ⟨hi _ (fun _ => closedBall_subset_closedBall hR.2)
    ((ht R hR _ hc).mono (hb _)),fun c hw => hi _
    (fun e => (hb c e).trans (closedBall_subset_closedBall hR.2)) (ht R hR c hw)⟩


end FoldManifolds
