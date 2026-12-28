module
public import Solution.Shadow.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entrance data for the mixed problem in physical slow coordinates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n i j : ℕ} {K b C M e t u T a v α β R L H σ N ι τ d δ r s : ℝ}
  {x y z : E} {X₀ X₁ : X} {w : W} {m : Frame} {S : Family} {Y Z F G : Path}
  {ν : ℕ → ℝ} {f g : ℝ → X}
variable {A : ℝ → E → E} {I : X → X} {V : ℝ → Twin} {x₁ x₂ : Twin}

def leaf (m : Frame) (w : W) := orbit m (par 0 (m.inverse w))
def leafEnd (m : Frame) (w : W) := m.stop (par 0 (m.inverse w))

structure GraphLeaf (p : Data) (n : ℕ) (e : ℝ) (m : Frame) (w : W) : Prop where
  section_mem : par 0 (m.inverse w) ∈ domain p n m.τ
  initial : leaf m w 0 = pt (Hgraph m w) (atBase p w)
  retained : P n (Hgraph m w) = Hgraph m w
  end_lt : leafEnd m w < horizon p e
  actual : Stop p n e 0 (leafEnd m w) (leaf m w)
  extended : Extended p n e 0 (horizon p e) (leaf m w - meanPath p e)

structure LipschitzEntrance (p : Data) (n : ℕ) (e C : ℝ) (m : Frame) : Prop where
  radius : 0 < p.r
  pos : 0 < C
  origin : ‖Hgraph m 0-flat (ub p)‖ ≤ C*e
  leaves : ∀ w ∈ ballN n (p.r/2), GraphLeaf p n e m w
  lip : ∀ w ∈ ballN n (p.r/2), ∀ z ∈ ballN n (p.r/2), ‖Hgraph m w-Hgraph m z‖ ≤ C*‖w-z‖

theorem EntryGraph.leaf {k : Critical} {f : ℝ → ℝ} (h : EntryGraph p n e C k m)
    (hl : LocalPassage p n e d m) (hc : Construction p n e f k m) (hw : w ∈ ballN n (p.r/2)) :
    GraphLeaf p n e m w := by
  obtain ⟨hw',he,_⟩ := h.2.2.2.2.2.1 _ (h.1 hw)
  let x := par 0 (m.inverse w)
  have hx : x ∈ domain p n m.τ := hl.entrance_mem hw'
  obtain ⟨_,_,hp,ht,hs,_⟩ := hl.2.2.2.2 x hx
  have ho : orbit m x 0 = m.ψ x := congrArg (fun z => m.ψ (par 0 z)) hp.1
  have hi : orbit m x 0 = pt (Hgraph m w) (atBase p w) := by
    rw [ho]
    refine pt_ext rfl ?_
    have hmean : (m.ψ x).snd 0 = p.b := by
      simpa [clock,x,bMean] using (hc.2 x (hl.in_cylinder hx)).mean
    change (m.ψ x).snd = vOf p.b w
    rw [← vOf_decompose (m.ψ x).snd,hmean]
    exact congrArg (vOf p.b) he
  have hr := hs.1.1.retained (left_mem_Icc.mpr hs.2.1)
  rw [show x.fst = 0 from rfl,hi] at hr
  exact ⟨hx,hi,hr.1,ht,hs,hp.2.2.2⟩

theorem PassageFamily.entrance (h : PassageFamily p K S) (hr : 0 < p.r) :
    ∃ D > 0, ∀ e ∈ Ioc 0 S.ε₀, ∀ n, LipschitzEntrance p n e D (S.m e n) := by
  obtain ⟨_,_,C,hC,hg⟩ := h.local_graph
  obtain ⟨_,_,_,_,hh⟩ := h.selection
  refine ⟨C,hC,fun e he n => ?_⟩
  obtain ⟨hl,hk⟩ := hg e he n
  refine ⟨hr,hC,?_,fun _ hw => hk.leaf hl ((hh _ he).2 n).2 hw,
    fun _ hw => (hk.2.2.2.2.2.2 _ hw).2⟩
  have hi := (hk.2.2.2.2.2.2 _ (zero_mem_ballN n (half_pos hr))).1
  simp only [jet,Pi.sub_apply,Function.comp_apply,atBase_zero,
    (h.selection.1.entrances n).base] at hi
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans hi

def moved (n : ℕ) (w : W) (x : X) := w-tail (P n x)
def mismatch (n : ℕ) (m : Frame) (w : W) (u x : X) :=
  P n (u-Hgraph m (moved n w x))

theorem moved_distance (n : ℕ) (w : W) (x y : X) :
    ‖moved n w x-moved n w y‖ ≤ ‖x-y‖ := by
  rw [moved,moved,sub_sub_sub_cancel_left,norm_sub_rev,← tailCL_apply,← tailCL_apply,
    ← map_sub,← P_sub]
  exact (norm_tail_le _).trans (norm_P_le _ _)

theorem moved_active (hw : w ∈ ballN n (p.r/4)) (hx : ‖X₀‖ ≤ p.r/4) :
    moved n w X₀ ∈ ballN n (p.r/2) := by
  refine ⟨by rw [moved,clip_sub,hw.1,clip_tail_fixed (P_idem _ _)],?_⟩
  exact (norm_sub_le _ _).trans_lt (by
    linarith [hw.2,(norm_tail_le _).trans ((norm_P_le n X₀).trans hx)])


namespace LipschitzEntrance
variable (h : LipschitzEntrance p n e C m)
include h

theorem mismatch_zero (hw : w ∈ ballN n (p.r/4)) (hu : P n X₀ = X₀) :
    mismatch n m w X₀ 0 = X₀-Hgraph m w := by
  have hi := h.leaves w ⟨hw.1,by linarith [hw.2,h.radius]⟩
  rw [mismatch,moved,P_zero,tail_zero,sub_zero,P_sub,hu,hi.retained]

theorem mismatch_lip (hw : w ∈ ballN n (p.r/4)) (hs : σ ∈ Ioc 0 1)
    (hσ : C*σ ≤ a/L) (hr : R ≤ p.r/4) (u : X)
    (hx : ‖X₀‖ ≤ R) (hy : ‖X₁‖ ≤ R) :
    ‖adjustedInput σ (mismatch n m w u) X₀ - adjustedInput σ (mismatch n m w u) X₁‖ ≤
      a/L*‖X₀-X₁‖ := by
  have hh (x : X) (hx : ‖x‖ ≤ R) : moved n w (σ • x) ∈ ballN n (p.r/2) :=
    moved_active hw (by rw [norm_smul,Real.norm_of_nonneg hs.1.le]
                        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hx.trans hr))
  rw [adjustedInput,adjustedInput,mismatch,mismatch,← P_sub,sub_sub_sub_cancel_left]
  have hi := (h.lip _ (hh _ hy) _ (hh _ hx)).trans
    (mul_le_mul_of_nonneg_left (moved_distance _ _ _ _) h.pos.le)
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hs.1.le,← mul_assoc,norm_sub_rev X₁] at hi
  exact (norm_P_le _ _).trans (hi.trans (mul_le_mul_of_nonneg_right hσ (norm_nonneg _)))

end LipschitzEntrance


end FoldManifolds
