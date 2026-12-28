module
public import Solution.Alignment.Area
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical margins for the three errors in the equal-mean comparison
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

structure Balance (z : Corridor q) (P₀' N H : ℝ) : Prop where
  slow : 1 ≤ P₀'
  fast : 1 ≤ N
  weight : 0 < H
  area : 1 + 4*compositionLip p q.b q.C q.l*z.d ≤ P₀'/2
  absorb : q.C*(P₀'+5)+3*z.δ ≤ q.block.L*N
  drift : 4*compositionLip p q.b q.C q.l*(N+P₀'+2) ≤ H

variable {P₀' : ℝ}

theorem Corridor.balance (z : Corridor q) : ∃ P₀' N H, Balance z P₀' N H := by
  let L := compositionLip p q.b q.C q.l
  let P₀' := max 1 (2*(1+4*L*z.d))
  let N := max 1 ((q.C*(P₀'+5)+3*z.δ)/q.block.L)
  exact ⟨P₀',N,max 1 (4*L*(N+P₀'+2)),le_max_left _ _,le_max_left _ _,one_pos.trans_le
    (le_max_left _ _),by linarith [show 2*(1+4*L*z.d) ≤ P₀' from le_max_right _ _],
    (div_le_iff₀' z.vertical.rate).mp (le_max_right _ _),le_max_right _ _⟩

structure Margin (z : Corridor q) (a r ι P₀' N H : ℝ) : Prop extends Balance z P₀' N H where
  width : ι ≤ 1
  wave : speedBound p q.l q.b q.C a r ≤ 1
  error : slopeCost p q.l q.b q.C*(2*r)*(N+P₀'+4) ≤ z.δ

theorem Balance.margin (h : Balance z P₀' N H) (ha : 0 < a) (hi : ι ≤ 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Margin z a r ι P₀' N H := by
  have hh := (q.domain.speed_limit ha).eventually (eventually_le_nhds zero_lt_one)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,
    tiny_mul (slopeCost p q.l q.b q.C*2*(N+P₀'+4)) z.vertical.positive] with r hr hd
  exact ⟨h,hi,hr,by linarith only [hd]⟩

structure Within (P₀' N W₀ : ℝ) (x y : X) (d : ℝ) : Prop where
  late : |d| ≤ W₀
  fast : ‖x‖ ≤ N*W₀
  slow : ‖y‖ ≤ P₀'*W₀

def InBounds (p : Data) (n : ℕ) (s e P₀' N W₀ : ℝ) (Y Z : Path) (φ : ℝ → ℝ) (v : ℝ) :=
  Within P₀' N W₀ (fastDiff p n s Y (Z ∘ φ) v) (slowDiff p n s Y Z (earlier φ v)) (timeSlip e φ v)

variable {W₀ : ℝ}

theorem Within.enlarge (h : Within P₀' N W₀ x y d) (hp : 1 ≤ P₀') (hn : 1 ≤ N) (hu : W₀ ≤ R) :
    Within P₀' N R x y d :=
  ⟨h.late.trans hu,h.fast.trans (mul_le_mul_of_nonneg_left hu (zero_le_one.trans hn)),
    h.slow.trans (mul_le_mul_of_nonneg_left hu (zero_le_one.trans hp))⟩

def clockSlope (p : Data) (w : E) := fv p.R (aMean w,bMean w,0)
def horizontalSlope (p : Data) (w : E) := fu p.R (aMean w,bMean w,0)

theorem Flight.slopes (h : Flight z a r D₀ ι e n Y t u) (hv : v ∈ Icc 0 u) :
    |horizontalSlope p (Y v)| ≤ q.block.L ∧ |clockSlope p (Y v)| ≤ q.C ∧
      clockSlope p (Y v) ≤ -(4*z.δ) := by
  obtain ⟨ha,ha',hb,hb'⟩ := h.means _ hv
  exact ⟨z.vertical.slope _ ha _ hb,(q.domain.budget.scalar.1.partial norm_eV).value
    (q.domain.scalar_box (by rw [abs_zero]; exact q.domain.entry.le) ha'
      (hb.trans (by linarith [q.domain.entry]))),z.vertical.down _ ha _ hb hb'⟩

end FoldManifolds
