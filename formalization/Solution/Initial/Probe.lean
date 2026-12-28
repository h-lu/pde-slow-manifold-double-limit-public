module
public import Solution.Initial.Cooling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choice of a finite background and a small test amplitude on each entrance ball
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

def displaced (w : W) (j : ℕ) (d : ℝ) := w+d • modeLabel j

theorem displaced_norm (w : W) (j : ℕ) (hd : 0 ≤ d) : ‖displaced w j d - w‖ = d := by
  rw [displaced,add_sub_cancel_left,norm_smul,modeLabel_norm,Real.norm_of_nonneg hd,mul_one]

theorem displaced_base (p : Data) (w : W) (hj : 0 < j) (d : ℝ) :
    atBase p (displaced w j d) = atBase p w+d • axis j := by
  rw [atBase,atBase,vOf,vOf,displaced,show ext (w+d • modeLabel j) =
    ext w+ext (d • modeLabel j) from extLI.map_add _ _,
    show ext (d • modeLabel j) = d • ext (modeLabel j) from extLI.map_smul d _,
    modeLabel_ext hj,add_assoc]

structure InitialWave (q : PreparedModel p) (R₀ : ℝ) where
  label : W
  amplitude : ℝ
  room : ℝ
  n : ℕ
  k : ℕ
  c : ℝ
  radius : R₀ ∈ Ioc 0 p.d
  base : label ∈ ballN 3 (R₀/4)
  positive : 0 < amplitude
  small : amplitude < R₀/4
  step : 2*amplitude ≤ room
  price : 0 < c
  test : CurvatureTest p q.K q.b room c (baseField p (q.κ pde) label) (atBase p label) k n
  close : ∀ j : ℕ, q.K*‖baseField p (q.κ pde) (displaced label j amplitude)-
    baseField p (q.κ pde) label‖ < room/2

theorem PreparedModel.initial_wave (q : PreparedModel p) (ha : ¬ Affine p) :
    ∀ᶠ R₀ in 𝓝[>] (0:ℝ), Nonempty (InitialWave q R₀) := by
  obtain ⟨δ,_,hd⟩ := q.block.tests.sections.root_domain q.domain.order q.domain.length q.domain.alg
  have h₁ := (le_max_left _ _).trans_lt q.block.tests.sections.2.2.1
  filter_upwards [hd,Ioc_mem_nhdsGT q.series.radius,Ioc_mem_nhdsGT q.domain.scale,
    tiny_mul (rootLip p) q.domain.scale] with R hR hr hr' hl
  have hg := (q.series.singular R hr pde).1.data
  have hh : ¬ Affine {p with r := R} := ha
  obtain ⟨z,hz,hn⟩ := hR.find_curvature hg hh (show 0 < R/4 by linarith [hr.1])
  let x := baseField p (q.κ pde) z
  let y := atBase p z
  have hw : z ∈ ballN pde (2*R) := ⟨clip_pde _,by linarith [hz.2,hr.1]⟩
  have hp : 1 ≤ rootLip p := hR.lip
  have hu : ‖x-flat (ub p)‖ ≤ rootLip p*‖z‖ := hR.magnitude hg hw
  have hx : pt x y ∈ fieldRegion q.K q.b 0 := by
    apply q.domain.region (by simpa using q.domain.entry.le)
    · rw [pt_fst]
      have ht := norm_sub_le_norm_sub_add_norm_sub x (flat (ub p)) 0
      rw [sub_zero,sub_zero,norm_flat] at ht
      linarith only [ht,h₁,hu,hl,mul_le_mul_of_nonneg_left (by linarith [hz.2,hr.1] : ‖z‖ ≤ R)
        (zero_le_one.trans hp)]
    rw [pt_snd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_flat,norm_ext,abs_of_pos q.domain.entry]
    linarith only [q.domain.entry,hz.2,hr'.2,hr.1]
  obtain ⟨r,hr₁,c,hc,k,n,ht⟩ := q.domain.detect hx hn
  obtain ⟨d,hd,hd',hd₀⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo 0 (R/4) from
    Ioo_mem_nhdsGT (by linarith [hr.1])).and ((tiny_mul 2 hr₁).and
      (tiny_mul (q.K*rootLip p) (half_pos hr₁)))).exists
  refine ⟨z,d,r,n,k,c,hr',hz,hd.1,hd.2,hd'.le,hc,ht,fun j => ?_⟩
  have hv : displaced z j d ∈ ballN pde (2*R) := by
    refine ⟨clip_pde _,(norm_le_norm_sub_add _ z).trans_lt ?_⟩
    rw [displaced_norm _ _ hd.1.le]
    linarith [hz.2,hd.2,hr.1]
  have hi : ‖baseField p (q.κ pde) (displaced z j d)-x‖ ≤
      rootLip p*‖displaced z j d-z‖ := hR.lip_strong hg hv hw
  rw [displaced_norm _ _ hd.1.le] at hi
  rw [mul_assoc] at hd₀
  exact (mul_le_mul_of_nonneg_left hi (zero_le_one.trans q.domain.alg.1)).trans_lt hd₀

end FoldManifolds

