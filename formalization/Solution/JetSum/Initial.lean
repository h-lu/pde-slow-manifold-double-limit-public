module
public import Solution.JetSum.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching the first material derivative to the declared starting map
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

theorem par_split (x : D) : x = x.fst • par 1 0 + par 0 x.snd := by
  exact par_ext (by simp) (by simp)

theorem PrefixJets.first (q : PrefixJets p n e f F) (hs : StartSmooth p n e f)
    (hx : x ∈ wideSet p e) (ht : t ∈ stepInterval p e) (u : D) :
    shiftedColumn p n e f F x u (J p e) t = fderiv ℝ (starterMap p n e f) (par t x.snd) u := by
  have hc := q.compatible hx (J p e) ht
  dsimp only at hc
  rw [q.wide.start_eq hx le_rfl] at hc
  have hv := (q.wide.start _ hx.2).evolution.compatible (hs.velocity hx.2) q.interval ht
  have hd := atStart_diff p n e f t x ((hs _ ht _ hx.2).differentiableAt one_ne_zero)
  have he : (fun y => readPrefix p n e f (J p e) y t) =ᶠ[𝓝 x]
      (fun y : D => started p n e f y.snd t) := by
    filter_upwards [(wide_open p e).eventually_mem hx] with y hy
    rw [q.wide.start_eq hy le_rfl]
  rw [shiftedColumn,hc.unique hv,pathColumn,he.fderiv_eq,hd.fderiv]
  conv => rhs; rw [par_split u,map_add,map_smul]
  rfl

theorem starter_derivative (hs : StartSmooth p n e f) (hw : ‖w‖ < 2*p.r)
    (ht : t ∈ stepInterval p e) (u : D) :
    fderiv ℝ (starterMap p n e f) (par t w) u =
      fderiv ℝ (starterMap p n e f) (par t (activeLow p n e w))
        (par u.fst (activeLow p n e u.snd)) := by
  let B := activeCL (J p e) ∘L activeCL n
  have he (x : D) : B x = par x.fst (activeLow p n e x.snd) := by
    simp only [B,ContinuousLinearMap.comp_apply,active_apply,par_fst,par_snd]; rfl
  let G := starterMap p n e f
  have hi : G ∘ B = G := by
    ext1 x
    rw [Function.comp_apply,he]
    simp only [G,starterMap,par_fst,par_snd,activeLow_apply,low,clip_comm n (J p e),clip_idem]
  have hh : DifferentiableAt ℝ G (B (par t w)) := by
    rw [he]
    exact (hs _ ht _ ((activeLow_norm _ _ _ _).trans_lt hw)).differentiableAt one_ne_zero
  have hv := (hh.hasFDerivAt.comp (par t w) B.hasFDerivAt).fderiv
  rw [hi,he] at hv
  change fderiv ℝ G _ _ = _
  rw [hv,ContinuousLinearMap.comp_apply,he]; rfl

theorem activeLow_lower (hi : i ≤ p.h) (n : ℕ) (e : ℝ) (w : W) :
    ‖lower p i (ext (activeLow p n e w))‖ ≤ ‖lower p i (ext w)‖ := by
  apply norm_le_of_coords
  intro j
  rw [lower_coord p hi,lower_coord p hi,activeLow_apply,low,ext_clip,ext_clip,P_apply,P_apply]
  split_ifs <;> simp <;> positivity

theorem StarterBounds.jet (hs : StarterBounds p S n e E₀) (hE : 0 ≤ E₀)
    (q : PrefixJets p n e (S.m e n) F) (hx : x ∈ wideSet p e)
    (ht : t ∈ stepInterval p e) (hi : i ∈ Icc (-p.h) p.h) (u : D) :
    let B := if 1/2 ≤ t then 1 else 1+(J p e:ℝ)^2
    ‖obs p i (shiftedColumn p n e (S.m e n) F x u (J p e) t)‖ ≤
      |u.fst| *(E₀*B)+E₀*‖lower p i (ext u.snd)‖ := by
  intro B
  let w := activeLow p n e x.snd
  let A := fderiv ℝ (starterMap p n e (S.m e n)) (par t w)
  have ha := activeLow_mem n e hx.2
  have hb := hs _ ha.1 ha.2 _ ht
  have h₁ : ‖obs p i (A (par 1 0))‖ ≤ E₀*B := by
    refine (norm_obs_le p hi.2 _).trans ?_
    unfold B
    split
    next h => rw [mul_one]; exact hb.2.2.1 h
    exact hb.2.1
  have h₂ := ((hb.2.2.2 _ hi).1 (activeLow p n e u.snd)).trans
    (mul_le_mul_of_nonneg_left (activeLow_lower hi.2 n e u.snd) hE)
  rw [q.first hs.smooth hx ht,starter_derivative hs.smooth hx.2 ht,
    par_split (par u.fst _),par_fst,par_snd,map_add,map_smul,← obsCL_apply hi.2,map_add,map_smul]
  refine (norm_add_le _ _).trans (add_le_add ?_ h₂)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)

end FoldManifolds
