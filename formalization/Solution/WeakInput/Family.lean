module
public import Solution.WeakInput.Exact
public import Solution.FixedPath.Physical
public import Solution.Threshold.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The estimates for every entrance in a fixed passage family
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
variable {k₀ z z' : ℕ} {G₀ : ℕ → Path} {U V₀ D₀ C₀ c a₀ : ℝ}
  {f' : Frame} {ν : ℕ → ℝ} {x₀ f₀ : ℝ → X} {y₀ : X}
variable {v₀ v₁ : W} {Y₁ Y₂ : E} {D₁ D₂ D₃ D₄ : ℝ}
variable {v₂ : W} {K₀ : ℝ} {k' : Critical}

theorem PassageFamily.inputs (h : PassageFamily p K S)
    (g : CutDomain p l K b C) (hd : RootDomain p δ) (hB : 0 < p.B)
    (hr : 0 < p.r) (hρ : 0 < p.ρ) :
    ∃ c > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n, ∀ w : W, ‖w‖ ≤ p.r/4 →
      ∀ i ∈ Icc (-p.h) p.h, InputPair p l n K b C e (Real.exp (S.C₀/e)) c i S w
        (entranceAt n (S.m e n) w) (entranceAt pde (S.m e pde) w) := by
  obtain ⟨hC,c,hc,hq⟩ := h.selection.2.1
  obtain ⟨_,_,hc'⟩ := h.selection.2.2
  have ht := (tendsto_inv_atTop_zero.comp (J_real_limit hB)).const_mul (firstLoss p l b C)
  rw [mul_zero] at ht
  refine ⟨c,hc,?_⟩
  filter_upwards [Ioc_mem_nhdsGT h.selection.1.2.1.1,Ioc_mem_nhdsGT g.entry,
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with e he hb h₀ n w hw i hi
  have he' : e ≤ 1/16 := he.2.trans h.selection.1.2.1.2.le
  obtain ⟨hsep,ha⟩ := hq e he
  have hu := (hsep.small hC.le ⟨he.1,he'⟩).1
  have hh : e^10 ≤ 1/4 := (pow_le_pow_left₀ he.1.le he' 10).trans (by norm_num)
  exact ⟨g,hr,hb,(Real.exp_pos _).le,hi,
    (h.physical_hits hr _ he n).at_entrance hρ hw,
    (h.physical_hits hr _ he pde).at_entrance hρ hw,
    fun j => ⟨((hc' e he).2 j).2,(ha j).2.1⟩,(ha n).2.2.2,
    ((hc' e he).2 pde).2.weak_chart g hd (h.selection.1.entrances _) hb
      (he'.trans (by norm_num)) h₀ (ha pde).2.2.1 (hu.trans hh) hi⟩

end FoldManifolds

