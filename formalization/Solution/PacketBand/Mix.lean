module
public import Solution.PacketBand.Size
public import Solution.LeastGain.Dimension
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An exact null direction among the normalized copies
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n k j m : ℕ} {e a b d l r u s t τ i T N C K V R : ℝ}
  {x y z f g G L : ℝ → X} {v w : X} {Y Z H F Y' Z' : Path} {m₀ : Frame}
  {c c' w₀ w₁ : W} {α : ℝ → ℝ} {κ : Critical} {ν : ℕ → ℝ}
variable {w' w₂ : X} {W₀ : ℝ → X} {A B D E₀ M₀ : ℝ}
variable {i₀ j₀ k₀ k₁ r₀ r₁ l₀ : ℕ} {X₀ X₁ X₂ : X} {a₀ b₀ c₀ a₁ b₁ : ℝ}
variable {H₀ : ℕ} {I I' : Fin (H₀+1)} {J₀ J₁ : Fin H₀}

def terminalMap {m : ℕ} (G : Fin (m+1) → X) :
    (Fin (m+1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun c j := ∑ i, c i * G i j.val
  map_add' c c' := by ext j; simp [add_mul,Finset.sum_add_distrib]
  map_smul' b c := by ext j; simp [Finset.mul_sum,mul_assoc]

theorem terminal_null (G : Fin (m+1) → X) :
    ∃ c, unitWeights c ∧ terminalMap G c = 0 := by
  have hi : ¬ Function.Injective (terminalMap G) := by
    intro h
    have hh := LinearMap.finrank_le_finrank_of_injective h
    simp only [Module.finrank_pi,Fintype.card_fin] at hh
    omega
  have hn : ∃ c, c ≠ 0 ∧ terminalMap G c = 0 := by
    by_contra! hb
    exact hi fun x y hx => sub_eq_zero.mp (by
      by_contra h
      exact hb _ h (by rw [map_sub,hx,sub_self]))
  obtain ⟨c,hc,ht⟩ := hn
  have hm : 0 < ∑ i, (c i)^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (f := fun j => c j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  refine ⟨(Real.sqrt (∑ i, (c i)^2))⁻¹ • c,?_,by rw [map_smul,ht,smul_zero]⟩
  simp only [unitWeights,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,inv_pow,
    Real.sq_sqrt hm.le,inv_mul_cancel₀ hm.ne']

theorem SlowLinear.mix {ι : Type} [Fintype ι] (h : SlowBox p e a)
    (hl : l ≤ u) (hg : ∀ t ∈ Icc l u, ‖G t‖ ≤ 2*slowWidth p)
    {f : ι → ℝ → X} (hf : ∀ i, SlowLinear p n e a l u G (f i)) (b : ι → ℝ) :
    SlowLinear p n e a l u G (∑ i, b i • f i) := by
  classical
  suffices ∀ s : Finset ι, SlowLinear p n e a l u G (∑ i ∈ s, b i • f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact SlowLinear.zero h hl hg n
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact SlowLinear.add h ((hf i).scale h _) ih

theorem LaunchBase.null_copies (h : LaunchBase p e a m₀ c) (n : ℕ) (v : X) :
    ∃ b, unitWeights b ∧ ∃ L, SlowLinear p pde e a 0 (last p e)
      (selfPotential p e (initialSlow m₀ c)) L ∧ L 0 = bandInput p n e a v b ∧
        ∀ j < J p e, L (last p e) j = 0 := by
  choose y hy h₀ using (fun i => h.linear (bandCopy p n e a v i))
  obtain ⟨b,hb,ht⟩ := terminal_null (m := J p e) (fun i => y i (last p e))
  have hi := h.branch.restrict (past_bounds p h.box.hh e).2.le h.zero le_rfl
  refine ⟨b,hb,_,SlowLinear.mix h.box h.zero (fun _ ht => hi.coeff hi ht) hy b,?_,?_⟩
  · simp only [Finset.sum_apply,Pi.smul_apply,h₀,bandInput]
  intro j hj
  change coeffCL j _ = _
  rw [Finset.sum_apply,map_sum]
  simp only [Pi.smul_apply,map_smul,coeffCL_apply,smul_eq_mul]
  exact congrFun ht ⟨j,hj⟩

end FoldManifolds

