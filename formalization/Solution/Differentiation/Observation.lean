module
public import Solution.Differentiation.Velocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The material derivative at the moving observation time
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

structure PrefixJets (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (F : ℕ → D → Path) : Prop where
  wide : WideSteps p n e f
  paths : ∀ j, PathFamily p n e (wideSet p e) (readPrefix p n e f j)
  speeds : Velocities p n e f F
  interval : past p e < last p e
  continuous : ∀ j, ContinuousOn (fun z : ℝ × D => pathColumn (readPrefix p n e f j) z.2 z.1)
    (stepInterval p e ×ˢ wideSet p e)
  vary : ∀ j x, x ∈ wideSet p e → ∀ u,
    VarPath p n e (readPrefix p n e f j x) 0 (fun t => pathColumn (readPrefix p n e f j) x t u)

theorem WideSteps.jets (hf : WideSteps p n e f) (hs : StartSmooth p n e f)
    (h : ForceJets p l K b C M) (g : ChainGate p l b C M e H N R) :
    ∃ F, PrefixJets p n e f F := by
  obtain ⟨F,hv⟩ := hf.velocities hs h g
  have hb := hf.family hs h g
  exact ⟨F,hf,hb,hv,h.interval g.parameter,
    fun j => hf.operators h g.parameter g.le_one (hb j),
    fun j _ hx => (hb j).variation h g.parameter g.le_one hx⟩

def evalPrefix (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (j : ℕ) : Chart :=
  fun x => readPrefix p n e f j x x.fst

def shiftedColumn (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (F : ℕ → D → Path)
    (x u : D) (j : ℕ) : Path :=
  fun t => u.fst • F j x t + pathColumn (readPrefix p n e f j) x t u

def observeCL : D →L[ℝ] ℝ × D := timeCL.prod (ContinuousLinearMap.id ℝ D)

theorem PathFamily.joint {B V : D → Path}
    (hb : PathFamily p n e (wideSet p e) B)
    (hv' : ∀ x ∈ wideSet p e, TimeCurve (past p e) (last p e) (B x) (V x))
    (hc' : ContinuousOn (fun z : ℝ × D => pathColumn B z.2 z.1) (stepInterval p e ×ˢ wideSet p e))
    (ht' : ContinuousOn (fun z : ℝ × D => V z.2 z.1) (stepInterval p e ×ˢ wideSet p e))
    (hx : x ∈ wideSet p e) :
    let G := fun z : ℝ × D => B z.2 z.1
    let L := jointColumn (V x x.fst) (pathColumn B x x.fst)
    ContDiffAt ℝ 1 G (x.fst,x) ∧ HasFDerivAt G L (x.fst,x) := by
  intro G L
  let U := Ioo (past p e) (last p e) ×ˢ wideSet p e
  let A := fun z : ℝ × D => pathColumn B z.2 z.1
  let b := fun z : ℝ × D => V z.2 z.1
  have ho : IsOpen U := isOpen_Ioo.prod (wide_open p e)
  have ht : (x.fst,x) ∈ U := ⟨hx.1,hx⟩
  have hm : U ⊆ stepInterval p e ×ˢ wideSet p e := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hd (z : ℝ × D) (hz : z ∈ U) :
      HasFDerivAt (fun y => G (z.1,y)) (A z) z.2 :=
    ((hb.fixed hz.2 (hm hz).1).differentiableAt one_ne_zero).hasFDerivAt
  have hv (z : ℝ × D) (hz : z ∈ U) :
      HasDerivAt (fun r => G (r,z.2)) (b z) z.1 := (hv' _ hz.2).derive _ hz.1
  have hc : ContinuousOn A U := hc'.mono hm
  exact ⟨parameter_smooth (f := G) (b := b) (A := A) ho ht hv hd (ht'.mono hm) hc,
    parameter_derivative (f := G) (A := A) (ho.mem_nhds ht) (hv _ ht) (hc.continuousAt (ho.mem_nhds ht)) hd⟩

namespace PrefixJets
variable (q : PrefixJets p n e f F) (hx : x ∈ wideSet p e)
include q hx

theorem variation (j : ℕ) (u : D) :
    VarPath p n e (readPrefix p n e f j x) u.fst (shiftedColumn p n e f F x u j) := by
  have hv := ((q.speeds.var j _ hx).scalar u.fst).add (q.vary j _ hx u)
  rw [mul_one,add_zero] at hv
  exact hv

theorem joint (j : ℕ) :
    let B := readPrefix p n e f j
    let G := fun z : ℝ × D => B z.2 z.1
    let L := jointColumn (F j x x.fst) (pathColumn B x x.fst)
    ContDiffAt ℝ 1 G (x.fst,x) ∧ HasFDerivAt G L (x.fst,x) :=
  (q.paths j).joint (q.speeds.curve j) (q.continuous j) (q.speeds.joint j) hx

theorem smooth (j : ℕ) : ContDiffAt ℝ 1 (evalPrefix p n e f j) x :=
  (q.joint hx j).1.comp (f := ⇑observeCL) x observeCL.contDiff.contDiffAt

theorem derivative (j : ℕ) (u : D) :
    fderiv ℝ (evalPrefix p n e f j) x u = shiftedColumn p n e f F x u j x.fst := by
  have hh := (q.joint hx j).2.comp (f := ⇑observeCL) x observeCL.hasFDerivAt
  exact DFunLike.congr_fun hh.fderiv u

theorem evaluation (j : ℕ) (ht : t ∈ stepInterval p e) :
    HasFDerivAt (fun y => readPrefix p n e f j y t)
      (pathColumn (readPrefix p n e f j) x t) x :=
  (((q.paths j).fixed hx ht).differentiableAt one_ne_zero).hasFDerivAt

theorem compatible (j : ℕ) (ht : t ∈ stepInterval p e) :
    let B := readPrefix p n e f j x
    Compatible p e (B t) (evalForce p n e B t) (F j x t) :=
  (q.wide.extended hx j).evolution.compatible (q.speeds.curve j _ hx) q.interval ht

end PrefixJets

end FoldManifolds
