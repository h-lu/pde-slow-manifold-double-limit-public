module
public import Solution.History.Jets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebra of weighted jets
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {V Y Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Set V} {σ α β M N : ℝ} {x z : V} {k : ℕ} {f g : V → ℝ → Y}

variable {A : V → ℝ → Y →L[ℝ] Z} {q₁ : V → ℝ → Z}

theorem HistBound.apply {a : ℝ → Y →L[ℝ] Z} {b : ℝ → Y} (ha : HistBound α M a)
    (hb : HistBound β N b) : HistBound (α+β) (M*N) (fun t => a t (b t)) := by
  refine ⟨ha.cont.clm_apply hb.cont,mul_nonneg ha.nonneg hb.nonneg,fun t => ?_⟩
  rw [historyWeight_add,mul_mul_mul_comm]
  exact ((a t).le_opNorm _).trans (mul_le_mul (ha.bound t) (hb.bound t) (norm_nonneg _)
    (mul_nonneg ha.nonneg (historyWeight_pos _ _).le))

omit [NormedSpace ℝ Y] [NormedSpace ℝ Z] in
theorem HistBound.pair {a : ℝ → Y} {b : ℝ → Z} (ha : HistBound α M a)
    (hb : HistBound α N b) : HistBound α (M+N) (fun t => (a t,b t)) := by
  refine ⟨ha.cont.prodMk hb.cont,add_nonneg ha.nonneg hb.nonneg,fun t => ?_⟩
  rw [Prod.norm_def]
  exact max_le ((ha.mono le_rfl (le_add_of_nonneg_right hb.nonneg)).bound _)
    ((hb.mono le_rfl (le_add_of_nonneg_left ha.nonneg)).bound _)

namespace HistJet

theorem const (hα : 0 ≤ α) (hσ : 0 ≤ σ) (y : Y) :
    HistJet S σ k α ‖y‖ (fun _ _ => y) := by
  induction k generalizing α y with
  | zero =>
    refine ⟨norm_nonneg _,fun _ _ => HistBound.const hα y,fun _ _ _ _ => ?_⟩
    rw [sub_self]
    exact (HistBound.zero _).mono le_rfl (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  | succ k ih =>
    refine ⟨(ih hα y).lip,fun _ _ => 0,fun _ _ _ => hasFDerivAt_const _ _,fun d => ?_⟩
    exact (ih (add_nonneg hα hσ) 0).mono le_rfl
      (by rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem add (h : HistJet S σ k α M f) (hg : HistJet S σ k α N g) :
    HistJet S σ k α (M+N) (f+g) := by
  induction k generalizing α M N f g with
  | zero =>
    refine ⟨add_nonneg h.nn hg.nn,fun _ hx => (h.base hx).add (hg.base hx),fun x hx z hz => ?_⟩
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    exact (h.diff hx hz).add (hg.diff hx hz)
  | succ k ih =>
    have hb := (ih h.weaken hg.weaken).lip
    obtain ⟨_,A,hA,h₁⟩ := h
    obtain ⟨_,B,hB,h₂⟩ := hg
    refine ⟨hb,A+B,fun x hx t => (hA x hx t).add (hB x hx t),fun d => ?_⟩
    rw [add_mul]; exact ih (h₁ d) (h₂ d)

theorem pair (h : HistJet S σ k α M f) (hg : HistJet S σ k α N q₁) :
    HistJet S σ k α (M+N) (fun x t => (f x t,q₁ x t)) := by
  induction k generalizing α M N f q₁ with
  | zero =>
    refine ⟨add_nonneg h.nn hg.nn,fun _ hx => (h.base hx).pair (hg.base hx),
      fun x hx z hz => ?_⟩
    rw [add_mul]; exact (h.diff hx hz).pair (hg.diff hx hz)
  | succ k ih =>
    have hb := (ih h.weaken hg.weaken).lip
    obtain ⟨_,A,hA,h₁⟩ := h
    obtain ⟨_,B,hB,h₂⟩ := hg
    refine ⟨hb,fun x t => (A x t).prod (B x t),
      fun x hx t => (hA x hx t).prodMk (hB x hx t),fun d => ?_⟩
    rw [add_mul]; exact ih (h₁ d) (h₂ d)

theorem map (h : HistJet S σ k α M f) (T : Y →L[ℝ] Z) :
    HistJet S σ k α (‖T‖*M) (fun x t => T (f x t)) := by
  induction k generalizing α M f with
  | zero =>
    have he := HistBound.const (α := 0) le_rfl T
    refine ⟨mul_nonneg (norm_nonneg _) h.nn,fun x hx => ?_,fun x hx z hz => ?_⟩
    · simpa only [zero_add] using he.apply (h.base hx)
    · rw [mul_assoc,show (fun t => T (f z t)) - (fun t => T (f x t)) =
          (fun t => T ((f z-f x) t)) by ext1 t; simp]
      simpa only [zero_add] using he.apply (h.diff hx hz)
  | succ k ih =>
    have hb := (ih h.weaken).lip
    obtain ⟨_,A,hA,h₁⟩ := h
    refine ⟨hb,fun x t => T.comp (A x t),
      fun x hx t => T.hasFDerivAt.comp x (hA x hx t),fun d => ?_⟩
    rw [mul_assoc]; exact ih (h₁ d)

theorem apply (h : HistJet S σ k α M A) (hg : HistJet S σ k β N f) :
    HistJet S σ k (α+β) (2^(k+1)*M*N) (fun x t => A x t (f x t)) := by
  induction k generalizing α β M N f A with
  | zero =>
    have hn := mul_nonneg h.nn hg.nn
    have h₁ : 2^((0:ℕ)+1)*M*N = M*N+M*N := by ring
    rw [h₁]
    refine ⟨add_nonneg hn hn,fun _ hx => ((h.base hx).apply (hg.base hx)).mono le_rfl
      (le_add_of_nonneg_right hn),fun x hx z hz => ?_⟩
    have ha := (h.diff hx hz).apply (hg.base hx)
    have hb := (h.base hz).apply (hg.diff hx hz)
    rw [add_right_comm] at ha
    rw [← add_assoc] at hb
    rw [show (fun t => A z t (f z t)) - (fun t => A x t (f x t)) =
      (fun t => (A z-A x) t (f x t)) + (fun t => A z t ((f z-f x) t)) by
        ext1 t; simp only [Pi.sub_apply,Pi.add_apply,sub_apply,map_sub]; abel]
    exact (ha.add hb).mono le_rfl (by exact le_of_eq (by ring))
  | succ k ih =>
    have hc := (ih h.weaken hg.weaken).lip
    have hn := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (k+1)) h.nn) hg.nn
    obtain ⟨hBA,B,hB,h₁⟩ := h
    obtain ⟨hCf,C,hC,h₂⟩ := hg
    have hm : 2^(k+1)*M*N ≤ 2^(k+1+1)*M*N := by rw [pow_succ _ (k+1)]; linarith
    refine ⟨hc.mono le_rfl hm,fun x t => (A x t).comp (C x t) + (B x t).flip (f x t),
      fun x hx t => (hB x hx t).clm_apply (hC x hx t),fun d => ?_⟩
    have hA : HistJet S σ (k+1) α M A := ⟨‹HistLip S σ α M A›,B,hB,h₁⟩
    have hf : HistJet S σ (k+1) β N f := ⟨‹HistLip S σ β N f›,C,hC,h₂⟩
    have ha := ih hA.weaken (h₂ d)
    have hb := ih (h₁ d) hf.weaken
    rw [← add_assoc] at ha
    rw [add_right_comm] at hb
    exact (ha.add hb).mono le_rfl (le_of_eq (by ring))

end HistJet

end FoldManifolds
