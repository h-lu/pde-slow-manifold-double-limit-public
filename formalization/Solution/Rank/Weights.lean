module
public import Solution.Rank.Forward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moving interior data and the shifted mixed equation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {ι : Type} {φ : Filter ι} {p : Data} {e t : ℝ} {A B : ι → Path}
  {Y Z : Path} {s : ι → ℝ}
variable {l n j : ℕ} {K b C M H N δ τ : ℝ} {r : ι → ℕ} {x y : E} {u : ι → E}
variable {U V G G' : ι → Path} {P F : Path} {a R ε : ℝ}

namespace PathLimit

theorem zero : PathLimit p e φ (fun _ => 0) 0 := const continuousOn_const

theorem diff (h : PathLimit p e φ A Y) (hc : ContinuousOn Y (stepInterval p e)) :
    PathLimit p e φ (fun i => A i - Y) 0 := by
  simpa only [sub_self] using h.sub (const hc)

theorem of_diff (h : PathLimit p e φ (fun i => A i - Y) 0)
    (hc : ContinuousOn Y (stepInterval p e)) : PathLimit p e φ A Y := by
  simpa only [zero_add,sub_add_cancel] using h.add (const hc)

theorem scale (h : PathLimit p e φ A Y) (hs : Tendsto s φ (𝓝 τ)) :
    PathLimit p e φ (fun i => s i • A i) (τ • Y) :=
  fun _ ht => (hs.comp tendsto_fst).smul (h _ ht)

theorem weight (h : PathLimit p e φ A 0) (j : ℕ) :
    PathLimit p e φ (fun i => tilting p e 0 j (A i)) 0 := by
  intro r hr
  have hu := ((tilt_continuous p e 0 j).continuousWithinAt (s := stepInterval p e)
    (x := r)).tendsto.comp (tendsto_snd (f := φ))
  simpa only [Pi.zero_apply,smul_zero] using! hu.smul (h r hr)

theorem unweight (h : PathLimit p e φ A 0) (j : ℕ) :
    PathLimit p e φ (fun i => untilting p e 0 j (A i)) 0 := by
  intro r hr
  have hu := ((tilt_continuous p e 0 j).continuousWithinAt (s := stepInterval p e)
    (x := r)).tendsto.comp (tendsto_snd (f := φ))
  simpa only [Pi.zero_apply,smul_zero] using! (hu.inv₀ (tilt_pos p e 0 j r).ne').smul (h r hr)

theorem edges (h : PathLimit p e φ A 0) (hl : past p e ≤ last p e) (j : ℕ) :
    PathLimit p e φ (fun i => edgeLift p e j (A i)) 0 := by
  refine of_estimate continuousOn_const (C := 4) ?_
  intro ε hε
  filter_upwards [h.uniform_zero hε] with i hi t _
  rw [Pi.zero_apply,sub_zero,edgeLift,Pi.add_apply]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add
    ((edgePart_norm _ _ _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (hi _ (left_mem_Icc.mpr hl)) zero_le_two))
    ((edgePart_norm _ _ _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (hi _ (right_mem_Icc.mpr hl)) zero_le_two))).trans_eq (by ring)

end PathLimit

theorem EdgeMatch.sub (h : EdgeMatch p e j Y Z) (h' : EdgeMatch p e j F P) :
    EdgeMatch p e j (Y-F) (Z-P) := by
  intro k
  simp only [Pi.sub_apply,WithLp.sub_fst,WithLp.sub_snd,lp.coeFn_sub,(h k).1,(h' k).1,
    true_and]
  exact fun hk => congrArg₂ (·-·) ((h k).2 hk) ((h' k).2 hk)

theorem EdgeMatch.tilted (h : EdgeMatch p e j Y Z) :
    EdgeMatch p e j (tilting p e 0 j Y) (tilting p e 0 j Z) := by
  intro k
  simp only [tilting,WithLp.smul_fst,WithLp.smul_snd,lp.coeFn_smul,Pi.smul_apply,
    (h k).1,true_and]
  intro hk
  rw [(h k).2 hk]

def boundaryError (p : Data) (e : ℝ) (j : ℕ) (B : Path) :=
  untilting p e 0 j (edgeLift p e j (tilting p e 0 j B))

theorem boundary_limit (h : PathLimit p e φ A 0) (hl : past p e ≤ last p e) (j : ℕ) :
    PathLimit p e φ (fun i => boundaryError p e j (A i)) 0 :=
  ((h.weight j).edges hl j).unweight j

theorem ResponseGate.stability (g : ResponseGate p e j K R H N)
    (hτ : τ ∈ stepInterval p e) (hc : Continuous F)
    (hr : EqOn Y (mixedInverse p e τ j a F) (stepInterval p e))
    (hs : ∀ t ∈ stepInterval p e, StepSource p e j K R (Y t) (F t-Z t))
    (hε : 0 ≤ ε) (ha : |a| ≤ ε) (hz : ∀ t ∈ stepInterval p e, ‖Z t‖ ≤ ε)
    (ht : t ∈ stepInterval p e) : ‖Y t‖ ≤ N^17*ε := by
  have hb := rowDecay_pos p g.row
  have h₀ : ε ≤ N*ε := le_mul_of_one_le_left hε g.one
  have h₁ : timeSpan p e*ε ≤ N*(rowDecay p j*ε+ε) :=
    (mul_le_mul_of_nonneg_right g.span_le hε).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hb.le hε)) g.pos.le)
  obtain ⟨f,s,hd⟩ := (Charge.uniform (j := j) hε hz).drive g hτ hc rfl hε le_rfl
    (le_refl 0) (by simpa only [add_zero] using ha.trans h₀) h₀ h₁ (by rwa [zero_add])
    (fun r hv => by rw [← hr hv]; exact hs r hv)
  rw [hr ht]
  exact hd.uniform g ht

end FoldManifolds
