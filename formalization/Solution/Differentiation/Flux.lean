module
public import Solution.Differentiation.Operators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The diffusion operator on differences at the left endpoint
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}

theorem Heat.endpoint {a l r : ℝ} {z v f : ℝ → ℝ}
    (h : Heat a l r z f) (hz : TimeCurve l r z v) (hf : ContinuousOn f (Icc l r))
    (hl : l < r) (ht : t ∈ Icc l r) : v t = -a*z t + f t := by
  have he : EqOn v (fun s => -a*z s + f s) (Ioo l r) :=
    fun _ hs => (hz.derive _ hs).unique (h.ode hf hs)
  exact he.of_subset_closure hz.speed ((continuousOn_const.mul hz.value).add hf)
    Ioo_subset_Icc_self (by rw [closure_Ioo hl.ne]) ht

theorem Evolution.compatible {F : Path} {l r : ℝ}
    (hy : Evolution p n e l r Y F) (hv : TimeCurve l r Y V)
    (hl : l < r) (ht : t ∈ Icc l r) : Compatible p e (Y t) (F t) (V t) := by
  intro j
  exact ⟨(hy.2.2.2.2 j).1.endpoint (hv.map (fastRow j))
      ((fastRow j).continuous.comp_continuousOn hy.2.2.1) hl ht,
    (hy.2.2.2.2 j).2.endpoint (hv.map (slowRow j))
      ((slowRow j).continuous.comp_continuousOn hy.2.2.1) hl ht⟩

def rateCut (p : Data) (m j : ℕ) := if j < m then μ p j else 0

theorem rateCut_bound (p : Data) (m j : ℕ) : |rateCut p m j| ≤ μ p m := by
  unfold rateCut
  split
  next h => rw [abs_of_nonneg (μ_nonneg p j)]; exact μ_mono p h.le
  rw [abs_zero]; exact μ_nonneg p m

def fluxCut (p : Data) (e : ℝ) (m : ℕ) : E →L[ℝ] E :=
  let L := diagonalCL (rateCut_bound p m)
  ptFast ∘L L ∘L fastCL + e • (ptSlow ∘L L ∘L slowCL)

theorem fluxCut_apply {z : E} (hm : 0 < m) (hz : restrictPair m z = z)
    (p : Data) (e : ℝ) (j : ℕ) :
    (fluxCut p e m z).fst j = μ p j * z.fst j ∧
    (fluxCut p e m z).snd j = e * μ p j * z.snd j := by
  let a := diagonal (rateCut p m)
  have he : fluxCut p e m z = pt (a z.fst) (e • a z.snd) := by
    change pt (a z.fst) 0 + e • pt 0 (a z.snd) = _
    exact pt_ext (by simp) (by simp)
  rw [he,pt_fst,pt_snd,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  unfold a
  rw [diagonal_apply (rateCut_bound p m),diagonal_apply (rateCut_bound p m),rateCut]
  by_cases hj : j < m
  · rw [ite_eq_left hj,mul_assoc]; exact ⟨rfl,rfl⟩
  have hk : ¬keeps m j := not_or.mpr ⟨hm.ne',hj⟩
  have h₁ : z.fst j = 0 := by rw [← hz,restrictPair_apply,pt_fst,P_apply,ite_eq_right hk]
  have h₂ : z.snd j = 0 := by rw [← hz,restrictPair_apply,pt_snd,P_apply,ite_eq_right hk]
  simp [h₁,h₂]

theorem Compatible.shift {x y f g v : E} (h : Compatible p e x f v)
    (hm : 0 < m) (hy : restrictPair m (y-x) = y-x) :
    Compatible p e y g (v + (g-f) - fluxCut p e m (y-x)) := by
  intro j
  obtain ⟨h₁,h₂⟩ := fluxCut_apply hm hy p e j
  simp only [WithLp.sub_fst,WithLp.sub_snd,WithLp.add_fst,WithLp.add_snd,
    lp.coeFn_add,lp.coeFn_sub,Pi.add_apply,Pi.sub_apply] at *
  rw [h₁,h₂,(h j).1,(h j).2]
  constructor <;> ring

end FoldManifolds

