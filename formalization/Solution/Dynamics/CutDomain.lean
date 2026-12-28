module
public import Solution.Composition.Smooth
public import Solution.Window.Rows
public import Solution.Dynamics.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single reaction domain for all cut trajectories and all ranks
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {l : ℕ} {K b C e t s : ℝ}

/-- All constants here are independent of the rank, the initial label and the fluctuation radius. -/
structure CutDomain (p : Data) (l : ℕ) (K b C : ℝ) : Prop where
  order : 1/2 < p.h
  length : 0 < p.L
  alg : AlgebraBound p K
  jets : p.h ≤ l
  budget : Budget (l+1) b C p.R
  cutoff : Cutoff p.χ
  scale : 0 < p.d
  entry : 0 < p.b
  margin : K*(2*p.b + 2*p.d) < b

theorem CutDomain.resize (h : CutDomain p l K b C) (r : ℝ) :
    CutDomain {p with r := r} l K b C :=
  ⟨h.order,h.length,h.alg,h.jets,h.budget,h.cutoff,h.scale,h.entry,h.margin⟩

theorem CutDomain.mem (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (ht : t ∈ Icc (past p e) (last p e)) (w : E) :
    cutPoint p e t w ∈ fieldRegion K b e := by
  have hK := zero_le_one.trans h.alg.1
  have hd := h.scale
  have hb := h.entry
  have hf : ‖cut p w.fst‖ ≤ 2*p.b+2*p.d :=
    (norm_cut_le_two p h.cutoff hd _).trans (le_add_of_nonneg_left (by positivity))
  have hs : ‖flat (clock p e t) + cut p w.snd‖ ≤ 2*p.b+2*p.d := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_cut_le_two p h.cutoff hd _))
    rw [norm_flat]
    exact clock_le p h.order he ht
  refine ⟨(mul_le_mul_of_nonneg_left hf hK).trans_lt h.margin,
    (mul_le_mul_of_nonneg_left hs hK).trans_lt h.margin,?_⟩
  rw [abs_of_pos he.1]
  exact he.2.trans ((show p.b ≤ 2*p.b+2*p.d by linarith).trans
    ((le_mul_of_one_le_left (by positivity) h.alg.1).trans h.margin.le))

theorem CutDomain.regular (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (ht : t ∈ Icc (past p e) (last p e)) (w : E) :
    Regular p e (cutPoint p e t w) :=
  (fieldRegion_box (h.mem he ht w)).regular h.order h.length h.alg h.budget
    (by exact h.jets.trans (by exact_mod_cast Nat.le_succ l))

def cutWidths (K : ℝ) (w : Windows) : Windows :=
  { w with
    cutMax := fun χ b C => min (w.cutMax χ b C) (b/(4*K))
    sectionMax := fun χ b C d => min (w.sectionMax χ b C d) (b/(4*K)) }

theorem cutWidths_positive {w : Windows} (hK : 1 ≤ K) (hw : Positive w) :
    Positive (cutWidths K w) := by
  have hk := zero_lt_one.trans_le hK
  intro χ hχ b hb C hC
  obtain ⟨hd,hs⟩ := hw χ hχ b hb C hC
  exact ⟨lt_min hd (by positivity),fun _ h =>
    lt_min (hs _ ⟨h.1,(lt_min_iff.mp h.2).1⟩) (by positivity)⟩

theorem cutWidths_fits {w : Windows} (hh : 1/2 < p.h) (hL : 0 < p.L)
    (ha : AlgebraBound p K) (hl : p.h ≤ l)
    (hf : Fits p (l+1) (cutWidths K w)) :
    Fits p (l+1) w ∧ ∃ b C, CutDomain p l K b C := by
  obtain ⟨hχ,hB,b,C,hR,⟨hd,hd'⟩,⟨hb,hb'⟩,⟨hρ,hρ'⟩,hm⟩ := hf
  have hk := zero_lt_one.trans_le ha.1
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd'
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb'
  exact ⟨⟨hχ,hB,b,C,hR,⟨hd,hd₁⟩,⟨hb,hb₁⟩,⟨hρ,(lt_min_iff.mp hρ').1⟩,hm⟩,
    b,C,hh,hL,ha,hl,hR,hχ,hd,hb,by
      linarith [(lt_div_iff₀ (by positivity : 0 < 4*K)).mp hd₂,
        (lt_div_iff₀ (by positivity : 0 < 4*K)).mp hb₂]⟩


end FoldManifolds
