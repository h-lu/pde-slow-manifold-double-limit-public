module
public import Solution.Cone.Startup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A section beyond the first hit, common to the extended and the physical paths
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {q : PreparedModel p} {γ : ℝ}

theorem tiny_mul (x : ℝ) (h : 0 < a) : ∀ᶠ r in 𝓝[>] (0:ℝ), x*r < a :=
  ((show Continuous (fun r : ℝ => x*r) by fun_prop).continuousAt (x := 0) |>.eventually
    (gt_mem_nhds (by simpa using h))).filter_mono nhdsWithin_le_nhds

structure Corridor (q : PreparedModel p) where
  d : ℝ
  σ : ℝ
  γ : ℝ
  R : ℝ
  H : ℝ
  δ : ℝ
  c : ℝ
  D : ℝ
  interior : d < q.branch.A
  crossing : CrossingControl p q.l q.K q.b q.C q.M q.block.A₂ q.block.V₂ q.block.L R H d σ γ q.block.b
  vertical : ClockRegion p q.block.A₂ q.block.L δ q.block.b
  positive : 0 < c
  small : 2*c ≤ baseSlope p
  lower : 2*q.block.L*c ≤ δ
  near : 0 < D
  reference : ∀ e ∈ Ioc 0 D, ∀ u ≤ testEnd p e, ∀ η ≤ D, ∀ φ,
    ScalarTrace p e u d η φ → |φ 0-ub p| < D →
      ∀ t ∈ Icc 0 u, |clock p e t-idealClock q.block.b (φ t)| < δ

theorem PreparedModel.corridor (q : PreparedModel p) : Nonempty (Corridor q) := by
  have h := q.block.tests
  have h₀ := q.domain
  have hs := h.sections
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min q.branch.upper (lt_min h.upper hs.2.2.1))
  obtain ⟨hi,hh⟩ := lt_min_iff.mp hd'
  have hA := (lt_min_iff.mp hh).1.le
  have hρ := hs.2.1
  have hρ' : p.ρ < q.block.A₂ := (le_max_right _ _).trans_lt h.upper
  have hx := h.scalar.right_pos q.reaction (a := p.ρ/2) ⟨by linarith,by linarith⟩ (by linarith)
  obtain ⟨σ,hσ,hσ'⟩ := exists_between (lt_min (half_pos hs.1) hx)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hσ'
  obtain ⟨γ,hγ⟩ := h.signs q.reaction hd hh ⟨hσ,h₁⟩ h₂
  obtain ⟨r,H,hw⟩ := h₀.wave_control h
  obtain ⟨R,hr,h₃,h₄⟩ := ((show ∀ᶠ R in 𝓝[>] (0:ℝ), R ∈ Ioo 0 (min r (p.d-d)) from
    Ioo_mem_nhdsGT (lt_min hw.positive (sub_pos.mpr hγ.scale))).and
      ((tiny_mul (phaseLip p q.l q.b q.C) hγ.pos).and
        (tiny_mul (2*d) (half_pos (mul_pos hγ.pos hs.1))))).exists
  obtain ⟨h₅,h₆⟩ := lt_min_iff.mp hr.2
  obtain ⟨δ,hδ⟩ := h.clock_region q.reaction
  obtain ⟨D,hD,hD'⟩ := h.scalar.reference q.reaction hA hδ.positive
  obtain ⟨c,hc,hc'⟩ := ((show ∀ᶠ c in 𝓝[>] (0:ℝ), c ∈ Ioc 0 (baseSlope p/2) from
    Ioc_mem_nhdsGT (half_pos hs.slope)).and (tiny_mul (2*q.block.L) hδ.positive)).exists
  exact ⟨d,σ,γ,R,H,δ,c,D,hi,⟨hw.shrink hr.1 h₅.le,hγ,hA,by linarith,h₃.le,h₄⟩,
    hδ,hc.1,by linarith [hc.2],hc'.le,hD,hD'⟩

variable {P₀' : Corridor q}

structure Flight (P₀' : Corridor q) (a r D₀ ι e : ℝ) (n : ℕ) (Y : Path) (t u : ℝ) : Prop extends
    Guided p n q.l q.K q.b q.C e u r a q.block.A₂ P₀'.δ q.block.b Y,
    PhysicalCrossing p n e P₀'.d P₀'.σ P₀'.γ r (phaseLip p q.l q.b q.C*r) Y t u where
  left : 8*a/e < t
  right : u < passageEnd p P₀'.σ e
  first_band : ∀ s ∈ Icc 0 (8*a/e), ‖Y s-flatPair (ub p) p.b‖ ≤ D₀
  cap : ∀ s ∈ Icc (3*a/e) (8*a/e), ‖fastVelocity p n e Y s‖ ≤ 2*baseSlope p*e
  cone : ∀ s ∈ Icc (3*a/e) u, InCone (P₀'.c*e) ι (fastVelocity p n e Y s)

end FoldManifolds

