module
public import Solution.PulseWitness.Scale
public import Solution.Realized.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single flat reaction and a single family give the witnesses on every ball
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
variable {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {t' u'' : ℝ}

variable {D₇ D₈ ε₀ R₁ D₉ : ℝ} {ε : ℕ → ℝ} {ν₀ : ℕ → ℕ}


def BandObstruction (p : Data) (S : Family) :=
  0 < tiltLower p ∧ ∃ S', S = hitFamily S' ∧ BandWitnesses p S'

theorem Sampled.obstruction (h : Sampled p K R₀ S) (hπ : p.L = Real.pi)
    (hB : 1 ≤ p.B) (hK : 1 ≤ K) (hm : SectionMargins p K)
    (hD : D₃ ∈ Ioc 0 (Real.exp (-1))) (hflat : p.R = flatReaction p.B D₃) :
    BandObstruction {p with r := R₀} S := by
  obtain ⟨q,z,j₀,S',E,_,hb,hs,hp,hS⟩ := h
  have hf : FlatPair p.R := by
    rw [hflat]
    exact flatReaction_pair (zero_lt_one.trans_le hB) _
  have hQ : QuadCase (chosen p p.B R₀) :=
    ⟨q.domain.order,hπ,hf.1,q.block.tests.sections,K,hK,hm⟩
  obtain ⟨δ,N,hd,ht⟩ := hs.heat hB
  refine ⟨hQ.lower_pos,S'.narrow E,hS,hp.witnesses (N:=N) hB hD hf ?_
    (hs.observed hB E) hQ hflat hb hd.toRootDomain ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT hs.passage.selection.1.2.1.1] with e he using hs.inside e he
  · filter_upwards [ht] with e he
    obtain ⟨H,hh⟩ := he
    exact ⟨H,hh.narrow E⟩

end FoldManifolds
