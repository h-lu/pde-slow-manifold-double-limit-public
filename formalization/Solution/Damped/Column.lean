module
public import Solution.Damped.Combine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One distinguished increment in damped norms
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
variable {O U Λ Q₀ d₀ C₀ : ℝ}

def DampedJet (p : Data) (n : ℕ) (e i : ℝ) (f : Frame) (F : ℕ → D → Path)
    (x u : D) (j : ℕ) (P R : ℝ) : Prop :=
  ∀ t ∈ stepInterval p e, (pulse R x.fst t * pastWeight p e x.fst (j-1) t) *
    (|u.fst| + ‖obs p i (shiftedColumn p n e f F x u j t)‖) ≤ P

namespace BandColumn
variable (g : BandColumn p l b C M e j H N) (h : ForceJets p l K b C M)
  (he : e ∈ Ioc 0 p.b) (hi : i ∈ Icc (-p.h) p.h)
include g h he hi

theorem damped_shift (ht₀ : x.fst ∈ stepInterval p e) (hr : R ∈ Icc 0 (bandWidth p e j)) (hb : DampedJet p n e i f F x u j P₀ R) :
    DampedLoad p l b C M e x.fst j (readStep n f j x) P₀ R (jetShift p n e i f F x u j) := by
  refine ⟨hr,ht₀,fun t ht => ⟨_,orderSize_nn p i (u.fst,shiftedColumn p n e f F x u j t),hb _ ht,?_⟩⟩
  simp only [jetShift,readPrefix_succ,Pi.add_apply,obs_smul hi.2]
  exact (h.shift_rows he g.parameter.2 g.row ht hi n _ _ _).scale he.1.le
    (by rw [abs_of_pos (tilt_pos _ _ _ _ _)])
    (by rw [abs_of_pos (tilt_pos _ _ _ _ _)])


end BandColumn

theorem BandChain.damped_column (g : BandChain p l b C M e H N R) (h : ForceJets p l K b C M)
    (hq : PrefixJets p n e f F) (hx : x ∈ wideSet p e) (hi : i ∈ Icc (-p.h) p.h)
    (hj : J p e ≤ j) (hd : |activeHigh p n e x j| ≤ 1)
    (hu : |u.fst| ≤ P₀) (hv : pastCost p l b C e x.fst*|u.fst| ≤ P₀)
    (ha : |lower p i (activeHigh p n e u) j| ≤ P₀)
    (hr : L ∈ Icc 0 (bandWidth p e j))
    (hw : bandFactor p e L*|activeHigh p n e x j| ≤ 1)
    (hb : DampedJet p n e i f F x u j P₀ L) (ht : t ∈ stepInterval p e) :
    ResponseColumn p e j (N^36) (columnUniform p l b C M H) P₀
      |lower p i (activeHigh p n e u) j| (bandFactor p e L*|activeHigh p n e x j|) 0 (jetRemainder p n e i f F x u j t) := by
  have hp := (abs_nonneg _).trans hu
  by_cases hj' : J p e ≤ j ∧ keeps n j
  · have gj := g.column j hj
    have hy := gj.tilt_bounds (g.step n) hj hj'.2 (wide_step hx)
      (hq.wide.extended hx j).continuous (fun _ ht => (hq.wide.extended hx j).fluc ht)
      (hq.wide.mixed hx hj') hd
    obtain ⟨G,hG,he,hf⟩ := hq.inverse hx hj' hi.2 u
    refine gj.damped_allowance h (wide_step hx) hy
      (gj.damped_shift h g.parameter hi (wide_step hx) hr hb) hw hG he
      (by rwa [← lower_coord p hi.2]) (by rw [lower_coord p hi.2])
      (gj.edge_charge h g.parameter hx hi hy hu hv) ?_ ht
    refine (gj.jet_feedback h g.parameter hi hq hx (g.test _ hj n hj'.2) u).congr ?_
    intro r hr
    rw [Pi.sub_apply,Pi.sub_apply,hf _ hr]
    rfl
  rw [hq.idle_row hx hj' u ht hi.2]
  exact .zero g.parameter.1.le g.assembly.exp_nn g.assembly.uniform hp (abs_nonneg _)
    (mul_nonneg (bandFactor_pos _ _ _).le (abs_nonneg _)) le_rfl




end FoldManifolds

