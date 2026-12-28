module
public import Solution.Relative.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A homogeneous induction for directions with zero prescribed high rows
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

structure LowJet (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (F : ℕ → D → Path)
    (x u : D) (T : ℝ) : Prop where
  jets : PrefixJets p n e f F
  domain : x ∈ jetDomain p e
  horizontal : u.fst = 0
  low : activeHigh p n e u = 0
  pos : 0 ≤ T
  first : ∀ t ∈ stepInterval p e, pastWeight p e x.fst (J p e-1) t *
    ‖shiftedColumn p n e f F x u (J p e) t‖ ≤ T

namespace LowJet
variable (q : LowJet p n e f F x u T)
  (g : ChainGate p l b C M e H N (2*p.r)) (h : ForceJets p l K b C M)
include q g h

theorem edge (r : ℕ) (t : ℝ) :
    edgeBlock p n e p.h f x u (J p e) r t = 0 := by
  have hh := g.edges (P₀ := 0) (r := r) (u := u) h.toCutDomain q.jets.wide q.domain.1
    q.domain.2.2.le ((activeHigh_norm _ _ _ _).trans (q.domain.1.2.le.trans g.small))
    (by rw [q.horizontal,abs_zero]) (by rw [q.horizontal,abs_zero,mul_zero]) le_rfl le_rfl t
  rw [mul_zero,zero_mul] at hh
  exact norm_le_zero_iff.mp hh

theorem column (hj : J p e ≤ j) (hp : JetBound p n e p.h f F x u j (2*T))
    (ht : t ∈ stepInterval p e) :
    ResponseColumn p e j (columnCost N) (columnUniform p l b C M H)
      (2*T) 0 |activeHigh p n e x j| 0 (jetRemainder p n e p.h f F x u j t) := by
  have ht' : 0 ≤ 2*T := mul_nonneg zero_le_two q.pos
  have hh := g.jet_column h q.jets q.domain.1 (show p.h ∈ Icc (-p.h) p.h from
    ⟨by linarith [h.order],le_rfl⟩) hj
    ((coord_le _ _).trans ((activeHigh_norm _ _ _ _).trans (q.domain.1.2.le.trans g.small)))
    (by rwa [q.horizontal,abs_zero]) (by rwa [q.horizontal,abs_zero,mul_zero])
    (by simpa only [lower_self,q.low,lp.coeFn_zero,Pi.zero_apply,abs_zero] using ht') hp ht
  simpa only [lower_self,q.low,lp.coeFn_zero,Pi.zero_apply,abs_zero] using hh

theorem block (hp : ∀ j ∈ Ico (J p e) m, JetBound p n e p.h f F x u j (2*T))
    (ht : t ∈ stepInterval p e) :
    ‖jetBlock p n e p.h f F x u (J p e) m t‖ ≤ T := by
  let v := fun j => restoreWeight p e x.fst m j t • jetRemainder p n e p.h f F x u j t
  have hT := mul_nonneg zero_le_two q.pos
  have hc (j) (hj : j ∈ Ico (J p e) m) :
      ResponseColumn p e j (columnCost N) (columnUniform p l b C M H)
        (2*T) 0 |activeHigh p n e x j| 0 (v j) :=
    (q.column g h hj.1 (hp j hj) ht).scale g.parameter.1.le g.assembly.exp_nn hT
      le_rfl (restoreWeight_bound p g.parameter.1.le _ _ hj.2)
  have hs := ResponseColumn.sum h.order h.length g.parameter.1 (J_pos p e)
    g.assembly.exp_nn g.assembly.uniform hT (.const_zero _ _) (high_size q.domain.1 n _ _)
    (.const_zero _ _) hc
  refine hs.trans ?_
  linarith only [mul_le_mul_of_nonneg_right g.assembly.decay hT,
    mul_le_mul_of_nonneg_right g.assembly.radius hT]

theorem estimate (hm : J p e ≤ m) : JetBound p n e p.h f F x u m (2*T) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t ht
    let w := pastWeight p e x.fst (m-1) t
    let z := fun r => shiftedColumn p n e f F x u r t
    have hw : 0 ≤ w := (pastWeight_pos _ _ _ _ _).le
    have hb := q.block g h (m := m) (fun j hj => ih j hj.2 hj.1) ht
    have hd : ‖w • (z m-z (J p e))‖ ≤ T := by
      unfold w z
      rw [← obs_self p (shiftedColumn _ _ _ _ _ _ _ _ _ - _),← jetBlock_eq le_rfl hm,
        q.edge g h,add_zero]
      exact hb
    have h₁ := (mul_le_mul_of_nonneg_right
      (pastWeight_antitone p g.parameter.1.le x.fst t (Nat.sub_le_sub_right hm 1))
      (norm_nonneg (z (J p e)))).trans (q.first t ht)
    rw [q.horizontal,abs_zero,zero_add,obs_self]
    have h₂ := norm_le_norm_sub_add (w • z m) (w • z (J p e))
    rw [← smul_sub] at h₂
    simp only [norm_smul,Real.norm_of_nonneg hw] at h₂ hd
    change w * ‖z (J p e)‖ ≤ _ at h₁
    change w * ‖z m‖ ≤ _
    linarith only [h₁,h₂,hd]

end LowJet

end FoldManifolds

