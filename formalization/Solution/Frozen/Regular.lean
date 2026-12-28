module
public import Solution.Frozen.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Returning from extended reactions to the original fields and modes
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K A V L A' V' a v : ℝ} {b : ℝ → ℝ} {R : Reaction} {x : E}

def PhysicalBox (p : Data) (A V : ℝ) (x : E) :=
  ∀ s, |field p x.fst s| ≤ A ∧ |field p x.snd s| ≤ V

theorem physical_flat (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
    {a v : ℝ} {y z : X} (h₁ : |a| + K*‖y‖ ≤ A) (h₂ : |v| + K*‖z‖ ≤ V) :
    PhysicalBox p A V (pt (flat a+y) (flat v+z)) := by
  intro s
  simp only [pt_fst,pt_snd,field_add p hh hL,field_flat]
  exact ⟨(abs_add_le _ _).trans ((add_le_add_right (ha.2.1 y s) _).trans h₁),
    (abs_add_le _ _).trans ((add_le_add_right (ha.2.1 z s) _).trans h₂)⟩

namespace ZeroExtension
variable (he : ZeroExtension p A' V' R) (hx : PhysicalBox p A' V' x)
include he hx

theorem fields :
    atField p p.R.f 0 x = atField p R.f 0 x ∧ atField p p.R.g 0 x = atField p R.g 0 x :=
  ⟨funext fun s => (he.values _ (hx s).1 _ (hx s).2).1.symm,
    funext fun s => (he.values _ (hx s).1 _ (hx s).2).2.symm⟩

theorem modes : mode p p.R.f 0 x = mode p R.f 0 x ∧ mode p p.R.g 0 x = mode p R.g 0 x := by
  obtain ⟨hf,hg⟩ := he.fields hx
  constructor <;> ext1 j <;> simp only [mode,hf,hg]

variable (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
include hh hL ha

theorem fast_mode (j : ℕ) : mode p p.R.f 0 x j = composeX p R.f 0 x j := by
  rw [(he.modes hx).1,composeX,pack_apply (composeX_global hh hL ha he.fast 0 x).1]

theorem regular (h : SectionBox p A V L b) (ha' : A' ≤ A) (hv' : V' ≤ V) : Regular p 0 x := by
  obtain ⟨hf,hg⟩ := he.modes hx
  have hc : Continuous (fun s => (field p x.fst s,field p x.snd s,(0:ℝ))) :=
    ((scale_of_order_length p hh hL).1 x.fst).1.prodMk
      (((scale_of_order_length p hh hL).1 x.snd).1.prodMk continuous_const)
  refine ⟨hf.symm ▸ (composeX_global hh hL ha he.fast 0 x).1,
    hg.symm ▸ (composeX_global hh hL ha he.slow 0 x).1,fun j F hF => ?_,
    fun s _ => h.original ((hx s).1.trans ha') ((hx s).2.trans hv')⟩
  have hc' : Continuous (atField p F 0 x) := by
    rcases hF with rfl | hF
    · rw [(he.fields hx).1]; exact he.fast.continuous.comp hc
    · rw [mem_singleton_iff] at hF
      rw [hF,(he.fields hx).2]; exact he.slow.continuous.comp hc
  exact (hc'.fun_mul (continuous_basis p j)).intervalIntegrable _ _

end ZeroExtension

end FoldManifolds

