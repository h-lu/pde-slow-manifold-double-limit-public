module
public import Solution.Height.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The positive mean strip crossed by the homogeneous trajectory
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}

theorem Homogeneous.strip (h : Homogeneous p e C τ t φ)
    (hb : 0 < p.b) (he : 0 < e) (hC : 0 < C) (ht : τ ≤ 0) (hη : η ∈ Ioc 0 p.ρ) :
    ∃ s ∈ Icc 0 t, 0 < p.R.f (0,clock p e s,e) ∧
    ∃ u ∈ Ioc s t, ∃ v ∈ Ioo s u, φ v ∈ Icc 0 η ∧
      p.R.f (φ v,clock p e v,e) = η/(u-s) := by
  obtain ⟨hr,_,h₀,h₁,_,_,hd⟩ := h
  have hi (x) (hx : x ∈ Icc 0 t) := hd x (Icc_subset_Icc_left ht hx)
  have hc : ContinuousOn φ (Icc 0 t) := fun x hx => (hi x hx).1.continuousAt.continuousWithinAt
  have hp (x) (hx : x ∈ Icc 0 t) := (div_pos he hC).trans_le (hi x hx).2
  have hm := strictMonoOn_of_deriv_pos (convex_Icc 0 t) hc (fun x hx => hp x (interior_subset hx))
  have hn : φ 0 < 0 := h₀.trans_lt (entryRoot_neg hb (Classical.epsilon_spec hr.exists))
  have hh := intermediate_value_Icc h₁.1 hc
  obtain ⟨s,hs,hz⟩ := hh (show (0:ℝ) ∈ Icc (φ 0) (φ t) from
    ⟨hn.le,hη.1.le.trans (hη.2.trans_eq h₁.2.1.symm)⟩)
  obtain ⟨u,hu,hg⟩ := hh (show η ∈ Icc (φ 0) (φ t) from
    ⟨(hn.trans hη.1).le,hη.2.trans_eq h₁.2.1.symm⟩)
  have hsu := (hm.lt_iff_lt hs hu).mp (hz.trans_lt (hη.1.trans_eq hg.symm))
  have hf := hp s hs
  rw [(hi s hs).1.deriv,hz] at hf
  have hI := Icc_subset_Icc hs.1 hu.2
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope φ (fun x => p.R.f (φ x,clock p e x,e))
    hsu (hc.mono hI) (fun x hx => (hi x (hI (Ioo_subset_Icc_self hx))).1)
  rw [hz,hg,sub_zero] at hv'
  have hv₀ := hI (Ioo_subset_Icc_self hv)
  exact ⟨s,hs,hf,u,⟨hsu,hu.2⟩,v,hv,⟨hz.symm.trans_le (hm hs hv₀ hv.1).le,
    (hm hv₀ hu hv.2).le.trans_eq hg⟩,hv'⟩

theorem PreparedModel.small_force {D : ℝ} (m : PreparedModel p) (he : e ∈ Ioc 0 p.b)
    (hη : η ∈ Ioc 0 p.ρ) (hr : e ≤ η^2) (ha : a ∈ Icc 0 η) (hv : |v| ≤ η^2)
    (hb : η^2 ≤ p.b) (hd : p.R.f (a,0,0) ≤ D*a^2) (hD : 0 < D) :
    p.R.f (a,v,e) ≤ (D+m.C)*η^2 := by
  have hi := m.domain
  have hu : |a| ≤ p.d := by
    rw [abs_of_nonneg ha.1]
    exact ha.2.trans (hη.2.trans ((le_max_right _ _).trans m.block.tests.sections.2.2.1.le))
  have hj := hi.budget.scalar.1.lipschitz (Nat.succ_pos _)
    (hi.scalar_box (show |e| ≤ p.b by rw [abs_of_pos he.1]; exact he.2) hu
      (hv.trans (by linarith [hi.entry])))
    (hi.scalar_box (by simpa using hi.entry.le : |(0:ℝ)| ≤ p.b) hu
      (show |(0:ℝ)| ≤ 2*p.b by rw [abs_zero]; linarith [hi.entry]))
  have hh : ‖((a,v,e):BoxPoint)-(a,0,0)‖ ≤ η^2 := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,sub_zero,norm_zero,Real.norm_eq_abs,
      abs_of_pos he.1]
    exact max_le (sq_nonneg _) (max_le hv hr)
  have hk := (le_abs_self _).trans (hj.trans (mul_le_mul_of_nonneg_left hh hi.budget.scalar.1.1))
  linarith only [hk,hd,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 ha.2 2) hD.le]

end FoldManifolds
