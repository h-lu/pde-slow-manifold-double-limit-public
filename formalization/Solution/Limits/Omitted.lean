module
public import Solution.Limits.Arcs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower bounds from the first omitted Neumann frequency
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {S : Family} {n : ℕ} {s e c C : ℝ} {m : Frame} {k : Critical}
  {w : W} {d : Bounds} {V Z : Set E}

theorem q_upper_nat (p : Data) (hn : 0 < n) : q p n ≤ (n:ℝ)^2 * q p 1 := by
  have ht : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold q
  rw [μ_eq_mul_sq]
  nlinarith

theorem omitted_weight (hs : s ≤ p.h) (hn : 0 < n) :
    (q p 1)^((s-p.h)/2) * rankRate p s n ≤ (q p n)^((s-p.h)/2) := by
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos (q_pos p n)
    (q_upper_nat p hn) (show (s-p.h)/2 ≤ 0 by linarith))
  rw [Real.mul_rpow (sq_nonneg _) (q_pos _ _).le, mul_comm,
    ← Real.rpow_natCast_mul (by positivity)]
  norm_num [rankRate]
  left; ring_nf

def omitted (p : Data) (n : ℕ) : W := (p.r/4) • axis (n-1)

def omissionConstant (p : Data) (s : ℝ) := (q p 1)^((s-p.h)/2) * (p.r/4)

theorem omissionConstant_pos (hr : 0 < p.r) (s : ℝ) : 0 < omissionConstant p s :=
  mul_pos (Real.rpow_pos_of_pos (q_pos p 1) _) (by positivity)

theorem omitted_mem (hr : 0 < p.r) (n : ℕ) :
    omitted p n ∈ ballN pde (p.r/2) ∧ omitted p n ∈ ballN pde p.r := by
  have he : ‖omitted p n‖ = p.r/4 := by
    simp [omitted,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact ⟨⟨clip_pde _,by linarith⟩,clip_pde _,by linarith⟩

theorem omitted_at (p : Data) (hn : 0 < n) : atBase p (omitted p n) n = p.r/4 := by
  simp [atBase,vOf,omitted,ext_apply,hn.ne']

theorem omitted_distance (hs : s ≤ p.h) (hr : 0 < p.r) (hn : 0 < n)
    {x z : E} (hx : P n x.snd = x.snd) (hz : z.snd n = p.r/4) :
    omissionConstant p s * rankRate p s n ≤ ‖obs p s x - obs p s z‖ := by
  have he : x.snd n = 0 := coord_eq_zero_of_P hn hx le_rfl
  refine le_trans ?_ ((coord_le (obs p s x - obs p s z).snd n).trans
    (WithLp.norm_snd_le _ _))
  change _ ≤ |(lower p s x.snd - lower p s z.snd) n|
  simp only [lp.coeFn_sub, Pi.sub_apply, lower_coord p hs,he,hz,mul_zero,zero_sub,abs_neg,
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos (q_pos p n) ((s-p.h)/2))
      (show 0 < p.r/4 by positivity))]
  rw [omissionConstant, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (omitted_weight hs hn) (by positivity)

theorem omission_lower (hs : s ≤ p.h) (hr : 0 < p.r) (hn : 0 < n)
    (hv : healthy V) (hz : healthy Z) (h : ∀ x ∈ V, P n x.snd = x.snd)
    (h₀ : ∃ z ∈ Z, z.snd n = p.r/4) :
    omissionConstant p s * rankRate p s n ≤ hd p s V Z := by
  obtain ⟨z,hz',he⟩ := h₀
  exact hd_lower hs hv hz hz' (fun x hx => omitted_distance hs hr hn (h x hx) he)

theorem LocalPassage.retains (h : LocalPassage p n e c m) :
    ∀ x ∈ manifold p n m, P n x.snd = x.snd := by
  rintro _ ⟨x,hx,rfl⟩
  exact (h.1.2 _ hx).1.2

theorem LocalPassage.entrance_mem (h : LocalPassage p n e c m) (hw : w ∈ ballN n p.r) :
    par 0 w ∈ domain p n m.τ :=
  ⟨hw,le_rfl,(h.2.2.2.1 w hw).2.2.1.le⟩

theorem LocalPassage.gamma_start (h : LocalPassage p n e c m) (hw : w ∈ ballN n p.r) :
    gamma m w 0 = m.ψ (par 0 w) := by
  have ht := (h.2.2.2.2 _ (h.entrance_mem hw)).2.2.1.1
  change m.ψ (par ((0:ℝ)*_) (m.lab (par 0 w) ((0:ℝ)*_))) = _
  rw [zero_mul]
  exact congrArg (fun z => m.ψ (par 0 z)) ht

theorem EntryGraph.omission (h : EntryGraph p pde e C k m)
    (hl : LocalPassage p pde e c m) (hr : 0 < p.r) (hn : 0 < n) :
    ∃ z ∈ reached p pde m, z.snd n = p.r/4 := by
  obtain ⟨w,hw,he⟩ := h.1 (omitted_mem hr n).1
  refine ⟨gamma m w 0,unionArcs_mem hw _,?_⟩
  rw [hl.gamma_start hw]
  have hj := congrArg (fun z : W => z (n-1)) he
  simpa [zEntry,omitted,Nat.sub_add_cancel hn] using hj

theorem Reduced.start (h : Reduced p n d k w) :
    singularArc p k w 0 = pt (U k (atBase p w)) (atBase p w) := by
  norm_num [singularArc,h.2.2.1]

theorem Core.omission (h : Core p S) (hr : 0 < p.r) (hn : 0 < n) :
    ∃ z ∈ singularSet p pde (S.crit pde), z.snd n = p.r/4 := by
  obtain ⟨d,hd⟩ := h.2.2.2.2.2
  have hw := (omitted_mem hr n).2
  refine ⟨singularArc p (S.crit pde) (omitted p n) 0,unionArcs_mem hw _,?_⟩
  rw [((hd pde).2 _ hw).1.start]
  exact omitted_at p hn

theorem SectionCore.omission (h : SectionCore p C S) (hr : 0 < p.r) (hn : 0 < n) :
    ∃ z ∈ singularSet p pde (S.crit pde), z.snd n = p.r/4 := by
  obtain ⟨d,Y,_,_,hd⟩ := h.2.2.2.2.2
  have hw := (omitted_mem hr n).2
  refine ⟨singularArc p (S.crit pde) (omitted p n) 0,unionArcs_mem hw _,?_⟩
  rw [((hd pde).2 _ hw).1.start]
  exact omitted_at p hn

/-- The same omitted frequency tests all three comparisons, even when labels
are matched by an arbitrary increasing change of time. -/
theorem omission_both (hr : 0 < p.r) (hs : s ≤ p.h) (hn : 0 < n)
    (hₙ : LocalPassage p n e c (S.m e n)) (h₀ : LocalPassage p pde e c (S.m e pde))
    (hg : EntryGraph p pde e C (S.crit pde) (S.m e pde))
    (hv : healthy (manifold p n (S.m e n)) ∧ healthy (reached p n (S.m e n)))
    (hv₀ : healthy (manifold p pde (S.m e pde)) ∧ healthy (reached p pde (S.m e pde)))
    (hz : healthy (singularSet p pde (S.crit pde)))
    (hZ : ∃ z ∈ singularSet p pde (S.crit pde), z.snd n = p.r/4) (i : Comparison) :
    omissionConstant p s * rankRate p s n ≤ rankError p S s e n i ∧
    omissionConstant p s * rankRate p s n ≤ totalError p S s e n i := by
  have hB := hg.omission h₀ hr hn
  have hret : ∀ x ∈ reached p n (S.m e n), P n x.snd = x.snd :=
    fun _ hx => hₙ.retains _ (hₙ.2.2.1 hx)
  cases i with
  | whole =>
    obtain ⟨z,hz',he⟩ := hB
    exact ⟨omission_lower hs hr hn hv.1 hv₀.1 hₙ.retains ⟨z,h₀.2.2.1 hz',he⟩,
      omission_lower hs hr hn hv.1 hz hₙ.retains hZ⟩
  | fromEntry =>
    exact ⟨omission_lower hs hr hn hv.2 hv₀.2 hret hB,
      omission_lower hs hr hn hv.2 hz hret hZ⟩
  | arcs =>
    exact ⟨(omission_lower hs hr hn hv.2 hv₀.2 hret hB).trans
      (hd_le_matched hs hv.2 hv₀.2),
      (omission_lower hs hr hn hv.2 hz hret hZ).trans (hd_le_matched hs hv.2 hz)⟩

theorem PartA.rank_lower (h : PartA p S) (hb : 0 < p.b) (hr : 0 < p.r)
    (hs : s ≤ p.h) (he : e ∈ Ioc 0 S.ε₀) (hn : 0 < n) (i : Comparison) :
    omissionConstant p s * rankRate p s n ≤ rankError p S s e n i ∧
    omissionConstant p s * rankRate p s n ≤ totalError p S s e n i := by
  obtain ⟨_,_,_,_,hm⟩ := h.2.2.2.1
  exact omission_both hr hs hn (hm _ he n).1 (hm _ he pde).1 (hm _ he pde).2
    (h.healthy hr he _) (h.healthy hr he _) (h.1.1.healthy hb hr _) (h.1.1.omission hr hn) i

theorem SectionA.rank_lower (h : SectionA p C S) (hb : 0 < p.b) (hr : 0 < p.r)
    (hs : s ≤ p.h) (he : e ∈ Ioc 0 S.ε₀) (hn : 0 < n) (i : Comparison) :
    omissionConstant p s * rankRate p s n ≤ rankError p S s e n i ∧
    omissionConstant p s * rankRate p s n ≤ totalError p S s e n i := by
  obtain ⟨_,_,_,_,hm⟩ := h.2.2.2.1
  obtain ⟨K,hk,_,_,hB,_⟩ := h.2.2.2.2 e he
  have hv := fun m => (hm e he m).1.healthy hr hk (hB m).2
  exact omission_both hr hs hn (hm _ he n).1 (hm _ he pde).1 (hm _ he pde).2
    (hv _) (hv _) (h.1.1.healthy hb hr _) (h.1.1.omission hr hn) i

theorem RawPassage.omission (h : RawPassage p S e pde) (hr : 0 < p.r) (hn : 0 < n) :
    ∃ z ∈ tube p pde (S.raw e pde), z.snd n = p.r/4 := by
  have hw := (omitted_mem hr n).2
  have ht := h.2.2.2.1 _ hw
  refine ⟨rawPath (S.raw e pde) (omitted p n) 0,⟨par 0 (omitted p n),⟨hw,le_rfl,ht.2.1.le⟩,rfl⟩,?_⟩
  rw [ht.1]
  exact omitted_at p hn

theorem raw_rank_lower (h : Core p S) (h₀ : RawPassage p S e pde)
    (hₙ : RawPassage p S e n) (hb : 0 < p.b) (hr : 0 < p.r) (hs : s ≤ p.h) (hn : 0 < n) :
    let T := fun j => tube p j (S.raw e j)
    omissionConstant p s * rankRate p s n ≤ hd p s (T n) (T pde) ∧
    omissionConstant p s * rankRate p s n ≤ hd p s (T n) (singularSet p pde (S.crit pde)) := by
  have hret : ∀ x ∈ tube p n (S.raw e n), P n x.snd = x.snd := by
    rintro _ ⟨x,hx,rfl⟩
    exact ((hₙ.2.2.2.2 hn).1.2 _ hx).1.2
  exact ⟨omission_lower hs hr hn hₙ.1 h₀.1 hret (h₀.omission hr hn),
    omission_lower hs hr hn hₙ.1 (h.healthy hb hr _) hret (h.omission hr hn)⟩

end FoldManifolds

