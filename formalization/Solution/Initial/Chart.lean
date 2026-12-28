module
public import Solution.Initial.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The physical entrance ball provides the required initial strip
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {j n k l i m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y x' y' : X} {F : Scalar} {Y Z : Path} {w w' v₀ v₁ : E}
  {φ ψ χ : ℝ → ℝ} {Δ T h₀ D₃ H₁ D₄ α β γ ξ B₀ C₀ E₀ R₀ R₁ : ℝ}
  {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {w₀ w₁ w₂ : W}
  {S : Family} {m₀ : Frame} {k₀ : Critical}

theorem entranceOrbit.mem (hw : w₀ ∈ ballN n p.r) (ht : t ∈ Icc 0 (m₀.stop (par 0 w₀)))
    (hp : 0 < m₀.stop (par 0 w₀)) : entranceOrbit m₀ w₀ t ∈ reached p n m₀ := by
  let u : unitInterval := ⟨t/m₀.stop (par 0 w₀),div_nonneg ht.1 hp.le,(div_le_one hp).mpr ht.2⟩
  refine mem_iUnion₂.mpr ⟨w₀,hw,u,?_⟩
  change entranceOrbit m₀ w₀ (t/m₀.stop (par 0 w₀)*m₀.stop (par 0 w₀)) = _
  rw [div_mul_cancel₀ _ hp.ne']

theorem ControlledPaths.covers (h : ControlledPaths j₀ B₀ R₀ S) :
    ∃ C > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), CoversStrip q R₀ C e
      (reached (chosen p B₀ R₀) pde (S.m e pde)) := by
  obtain ⟨_,_,C,hC,hg⟩ := h.passage.local_graph
  obtain ⟨_,_,hh⟩ := h.passage.selection.2.2
  refine ⟨C,hC,?_⟩
  filter_upwards [Ioc_mem_nhdsGT h.small,Ioc_mem_nhdsGT (show 0 < 3*j₀.a by
    linarith [j₀.age])] with e he ht w hw
  obtain ⟨hl,hk⟩ := hg _ he pde
  let f := S.m e pde
  have hi := hk.leaf hl ((hh _ he).2 pde).2 hw
  have hw' : f.inverse w ∈ ballN pde R₀ := (hk.2.2.2.2.2.1 w (hk.1 hw)).1
  obtain ⟨u,hf⟩ := (h.paths _ he pde).arcs _ hw'
  have ha := ((one_le_div he.1).mpr ht.2).trans hf.third
  have hz := (hk.2.2.2.2.2.2 w hw).1
  rw [h.series] at hz
  refine ⟨_,_,_,_,hf.toMovingFields,ha.trans hf.exit.2.le,?_,?_,fun t hv =>
    entranceOrbit.mem hw' ⟨hv.1,hv.2.trans ha⟩ (zero_lt_one.trans_le ha)⟩
  · change (leaf f w 0).snd = _
    rw [hi.initial]; rfl
  change ‖(leaf f w 0).fst-_‖ ≤ _
  rw [hi.initial,pt_fst]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans hz

theorem PreparedModel.witness (q : PreparedModel p) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {B : ℝ} {S : Family} {z : Corridor q} {j₀ : PathBounds z},
      PairedPaths j₀ B r S → ∃ c > 0, ∀ᶠ e in 𝓝[>] (0:ℝ),
        IntrinsicWitness (chosen p B r) S c e := by
  by_cases hβ : exponent p = 2/3
  · exact q.fold_witness hβ
  have ha : ¬ Affine p := fun h => hβ (by rw [exponent,βh,ite_eq_left h,min_eq_right (by norm_num)])
  have hh : p.h < 2/3 := by
    by_contra! hi
    exact hβ (by rw [exponent,βh,ite_eq_right ha,min_eq_right (le_min hi (by norm_num))])
  have heq : exponent p = p.h := by
    rw [exponent,βh,ite_eq_right ha,min_eq_left (show p.h ≤ 1 by linarith),min_eq_left hh.le]
  filter_upwards [q.initial_wave ha,q.feet] with r hr hf B S z j₀ h
  obtain ⟨v⟩ := hr
  obtain ⟨C,_,hc⟩ := h.covers
  obtain ⟨c,hc',hl⟩ := v.lower (by linarith) C
  refine ⟨c,hc',?_⟩
  filter_upwards [hc,hl] with e he ht
  unfold IntrinsicWitness
  rw [h.series,show delay (chosen p B r) e = e^p.h from show delay p e = e^p.h by rw [delay,heq]]
  exact ht _ _ he (hf B)

end FoldManifolds
