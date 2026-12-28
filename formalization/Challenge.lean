module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Galerkin limits of slow manifolds through a reaction–diffusion fold
Haibo Lu, frozen 51-page manuscript. Unproved propositions for semantic review.
Fourier coordinates throughout. Rank zero denotes the untruncated PDE.
-/
@[expose] public section
noncomputable section
namespace FoldManifolds
open Filter Set Metric Topology MeasureTheory
open scoped Classical ContDiff
set_option autoImplicit false

/-- Real ℓ² in the orthonormal coordinates of the order under consideration. -/ abbrev X := lp (fun _ : ℕ => ℝ) 2
/-- A label's slot k stores the h-unit coefficient at frequency k+1. -/ abbrev W := X
/-- Phase space, with the Hilbert sum of the two field norms. -/ abbrev E := WithLp 2 (X × X)
/-- One real coordinate and the Hilbert space of all fluctuation labels. -/ abbrev D := WithLp 2 (ℝ × W)
/-- Bounded linearized time and label map. -/ abbrev Col := D →L[ℝ] E
/-- Ambient-to-parameter operator. -/ abbrev Inv := E →L[ℝ] D
/-- Ambient operator, in particular a tangent projection. -/ abbrev EndE := E →L[ℝ] E
/-- A path is constrained only on the intervals specified in each predicate. -/ abbrev Path := ℝ → E
/-- A map on a surrounding space for differentiation even at a section. -/ abbrev Chart := D → E
/-- A scalar function of pointwise fast field, slow field and parameter. -/ abbrev Scalar := (ℝ × ℝ × ℝ) → ℝ
/-- The fast reaction f and the slow feedback g before subtracting its mean. -/ structure Reaction where
  f : Scalar
  g : Scalar
/-- Entrance order, length, reactions, cutoff and scale, two sections, exponent B and radius. -/ structure Data where
  h : ℝ
  L : ℝ
  R : Reaction
  χ : ℝ → ℝ
  d : ℝ
  b : ℝ
  ρ : ℝ
  B : ℝ
  r : ℝ

/-- Both reactions are smooth at every point of a closed local cube. -/
def SmoothOnBox (R : Reaction) (l : ℝ) : Prop :=
  ∀ x ∈ closedBall (0 : ℝ × ℝ × ℝ) l, ContDiffAt ℝ ∞ R.f x ∧ ContDiffAt ℝ ∞ R.g x
/-- The germ in (2.2), with two-sided smoothness and a one-sided growth bound. -/
def Admissible (R : Reaction) : Prop :=
  ∃ l > 0, SmoothOnBox R l ∧ ∃ C > 0, ∀ u v e : ℝ, ‖(u,v,e)‖ ≤ l → 0 ≤ e →
    |R.f (u,v,e) - (u^2 - v)| ≤ C * (e + |u*v| + v^2 + |u|^3)
/-- Smooth profile of the squared prefix norm in (5.1). -/ def Cutoff (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ ∀ x : ℝ, χ x ∈ Icc 0 1 ∧ (x ≤ 1 → χ x = 1) ∧ (4 ≤ x → χ x = 0)
/-- Infinite rank. -/ def pde : ℕ := 0
/-- The retained frequencies are 0 through n−1 at positive rank. -/ def keeps (n j : ℕ) : Prop := n = pde ∨ j < n
/-- Totalization outside ℓ². Only coordinate restrictions, shifts, finite support and
bounded multipliers are packed. Nonlinear forces must have honest ℓ² realizations. -/
def pack (a : ℕ → ℝ) : X := if h : Memℓp a 2 then ⟨a,h⟩ else 0
/-- Orthogonal Neumann prefix projection on a full field. -/
def P (n : ℕ) (x : X) := pack fun j => if keeps n j then x j else 0
/-- Remove just the mean. -/ def Q (x : X) := x - P 1 x
/-- A constant field. -/ def flat (b : ℝ) := pack fun j => if j = 0 then b else 0
/-- Insert a zero mean. -/ def ext (w : W) := pack fun j => if j = 0 then 0 else w (j-1)
/-- Take the fluctuation coordinates. -/ def tail (x : X) : W := pack fun j => x (j+1)
/-- Project a label in shifted coordinates. -/ def clip (n : ℕ) (w : W) := tail (P n (ext w))
/-- Open ball in the retained label space, including the trivial rank-one case. -/
def ballN (n : ℕ) (r : ℝ) := {w : W | clip n w = w ∧ ‖w‖ < r}
/-- Parameter pair. -/ def par (t : ℝ) (w : W) : D := WithLp.toLp 2 (t,w)
/-- Field pair. -/ def pt (u v : X) : E := WithLp.toLp 2 (u,v)
/-- Both fields lie in the equation space of rank n. -/
def retained (n : ℕ) (y : E) := P n y.fst = y.fst ∧ P n y.snd = y.snd
/-- Spatial average of the fast field. -/ def aMean (y : E) := y.fst 0
/-- Spatial average of the slow field. -/ def bMean (y : E) := y.snd 0
/-- A unit field vector in the stored coordinates. -/ def axis (j : ℕ) := pack fun k => if k = j then 1 else 0
variable (p : Data)
/-- Eigenvalue of minus the Neumann Laplacian. -/ def μ (j : ℕ) := ((j:ℝ) * Real.pi / p.L)^2
/-- Inhomogeneous Sobolev weight. -/ def q (j : ℕ) := 1 + μ p j
/-- Cosines orthonormal for the spatial average on the centered interval. -/
def basis (j : ℕ) (s : ℝ) := if j = 0 then 1 else
  Real.sqrt 2 * Real.cos ((j:ℝ) * Real.pi * (s + p.L/2) / p.L)
/-- Ordinary cosine coefficient of an h-field. -/ def coeff (w : X) (j : ℕ) := (q p j)^(-p.h/2) * w j
/-- Even periodically reflected reconstruction. -/ def field (w : X) (s : ℝ) := ∑' j, coeff p w j * basis p j s
/-- Isometric s-coordinates of a given h-field, used only for s ≤ h. -/
def lower (s : ℝ) (w : X) := pack fun j => (q p j)^((s-p.h)/2) * w j
/-- The pair in observation coordinates. -/ def obs (s : ℝ) (y : E) := pt (lower p s y.fst) (lower p s y.snd)
/-- Evaluate a reaction in physical space before projection. -/ def atField (F : Scalar) (e : ℝ) (y : E) (s : ℝ) :=
  F (field p y.fst s, field p y.snd s, e)
/-- Average Fourier integral returned in h-units. -/ def mode (F : Scalar) (e : ℝ) (y : E) (j : ℕ) :=
  (q p j)^(p.h/2) * ((∫ s in (-p.L/2)..(p.L/2), atField p F e y s * basis p j s) / p.L)
/-- Both compositions exist at full rank and stay in the smooth domain. -/ def Regular (e : ℝ) (y : E) :=
  Memℓp (mode p p.R.f e y) 2 ∧ Memℓp (mode p p.R.g e y) 2 ∧
  (∀ j, ∀ F₀ ∈ ({p.R.f,p.R.g} : Set Scalar),
    IntervalIntegrable (fun s => atField p F₀ e y s * basis p j s) volume (-p.L/2) (p.L/2)) ∧
  ∀ s ∈ Icc (-p.L/2) (p.L/2), let z := (field p y.fst s, field p y.snd s,e)
    ContDiffAt ℝ ∞ p.R.f z ∧ ContDiffAt ℝ ∞ p.R.g z
/-- Exact mean of v at fast time t from the entrance. -/ def clock (e t : ℝ) := p.b - e*t
/-- Frequency-preserving prefix cutoff (5.1) on a single field. -/
def cut (w : X) := pack fun j => w j * p.χ (‖P (j+1) w‖^2 / p.d^2)
/-- Cut u and z separately and restore the uncut slow mean. -/
def cutPoint (e t : ℝ) (w : E) := pt (cut p w.fst) (flat (clock p e t) + cut p w.snd)
/-- Retained fast reaction coefficient. -/ def force (n : ℕ) (e : ℝ) (y : E) (j : ℕ) :=
  if keeps n j then mode p p.R.f e y j else 0
/-- Slow-time source with constant mode −1 and mean-subtracted projected feedback. -/
def slow (n : ℕ) (e : ℝ) (y : E) (j : ℕ) :=
  if j = 0 then -1 else if keeps n j then mode p p.R.g e y j else 0
/-- The two fast-time forcings in (2.2). -/ def source (n : ℕ) (e : ℝ) (y F : E) :=
  Regular p e y ∧ ∀ j, F.fst j = force p n e y j ∧ F.snd j = e * slow p n e y j

/-- Scalar Duhamel identities with continuous Hilbert-space forcing. -/ def Heat (k l u : ℝ) (x f : ℝ → ℝ) :=
  ∀ t ∈ Icc l u, x t = Real.exp (-k*(t-l))*x l +
    ∫ r in l..t, Real.exp (-k*(t-r))*f r
/-- Duhamel evolution for the two diffusivities 1 and ε, in the retained phase space. -/
def Evolution (n : ℕ) (e l u : ℝ) (Y F : Path) :=
  l ≤ u ∧ ContinuousOn Y (Icc l u) ∧ ContinuousOn F (Icc l u) ∧
  (∀ t ∈ Icc l u, retained n (Y t)) ∧ ∀ j,
    Heat (μ p j) l u (fun t => (Y t).fst j) (fun t => (F t).fst j) ∧
    Heat (e * μ p j) l u (fun t => (Y t).snd j) (fun t => (F t).snd j)
/-- Original PDE or spectral Galerkin solution. At zero parameter v is frozen. -/
def Mild (n : ℕ) (e l u : ℝ) (Y : Path) :=
  ∃ F, Evolution p n e l u Y F ∧ ∀ t ∈ Icc l u, source p n e (Y t) (F t)
/-- Existence on the interval and agreement with every solution from the same datum on each prefix. -/
def Flow (n : ℕ) (e l u : ℝ) (Y : Path) :=
  Mild p n e l u Y ∧ ∀ v ∈ Icc l u, ∀ Z, Mild p n e l v Z → Z l = Y l → EqOn Z Y (Icc l v)
/-- First hit from strictly below, allowing a point already at exit. -/ def First (φ : ℝ → ℝ) (l t α : ℝ) :=
  l ≤ t ∧ φ t = α ∧ ∀ s ∈ Ico l t, φ s < α
/-- Unique mild solution up to its own first exit. -/ def Stop (n : ℕ) (e l u : ℝ) (Y : Path) :=
  Flow p n e l u Y ∧ First (aMean ∘ Y) l u p.ρ

/- The equilibrium, the reduced orbit and its outgoing frozen-fast branch. -/
/-- Negative-root isolating interval for sufficiently small fixed entrance mean. -/
def rootWindow := Ioo (-2*Real.sqrt p.b) (-Real.sqrt p.b/2)
/-- Negative homogeneous elliptic root at entry. -/
def ub := Classical.epsilon fun u => u ∈ rootWindow p ∧ p.R.f (u,p.b,0) = 0
/-- Fast partial derivative at the base root. -/ def pb := deriv (fun u => p.R.f (u,p.b,0)) (ub p)
/-- Slow-field partial derivative at the base root. -/ def qb := deriv (fun v => p.R.f (ub p,v,0)) p.b
/-- Scalar anchoring condition in (3.20). -/
def entryRoot (e u : ℝ) := u ∈ rootWindow p ∧ p.R.f (u,p.b,e) = e * qb p / pb p
/-- Prepared homogeneous entrance. Uniqueness in the window is required below. -/
def ai (e : ℝ) := Classical.epsilon (entryRoot p e)
/-- Vanishing second v derivative on a whole neighborhood at zero parameter. -/
def AffinePatch (l : ℝ) := ∀ u v : ℝ, |u - ub p| < l → |v - p.b| < l →
  iteratedDeriv 2 (fun z => p.R.f (u,z,0)) v = 0
/-- The local affine alternative of (2.10). -/ def Affine := ∃ l > 0, AffinePatch p l
/-- Entrance exponent before comparison with the fold delay. -/ def βh := if Affine p then (1:ℝ) else min p.h 1
/-- Sharp ε exponent λₕ from (2.10). -/ def exponent := min (βh p) (2/3)

/-- Rank-dependent frozen graph, fold, square-root factor, reduced field and contact time. -/ structure Critical where
  G : D → X
  B : D → ℝ
  af : W → ℝ
  factor : D → ℝ
  red : W → ℝ → X
  T : W → ℝ
/-- A common graph box, admissible height and uniform lower and upper constants. -/ structure Bounds where
  A : ℝ
  V : ℝ
  Z : ℝ
  H : ℝ
  c : ℝ
  C : ℝ

/-- A slow field from mean and fluctuation label. -/ def vOf (b : ℝ) (z : W) := flat b + ext z
/-- Physical slow entrance. -/ def atBase (z : W) := vOf p.b z
/-- Fold height in the mean of v. -/ def bf (k : Critical) (z : W) := k.B (par (k.af z) z)
/-- Signed height above the fold. -/ def height (k : Critical) (v : X) := v 0 - bf k (tail v)
/-- Attracting root including its limit at contact. -/ def aMinus (k : Critical) (v : X) :=
  let h := Real.sqrt (height k v)
  k.af (tail v) - h * k.factor (par h (tail v))
/-- The full fast field on the frozen graph. -/ def surface (k : Critical) (a : ℝ) (v : X) := flat a + k.G (par a v)
/-- The chosen elliptic branch. -/ def U (k : Critical) (v : X) := surface k (aMinus k v) v
/-- Mean velocity on the frozen graph. -/
def F (k : Critical) (a : ℝ) (v : X) := mode p p.R.f 0 (pt (surface k a v) v) 0
/-- The Neumann Laplacian is an order-h field. -/ def DomDelta (u : X) := Memℓp (fun j => μ p j * u j) 2
/-- Stationary fast equation with the given slow field. -/ def Elliptic (n : ℕ) (u v : X) :=
  DomDelta p u ∧ retained n (pt u v) ∧ Regular p 0 (pt u v) ∧ ∀ j, μ p j * u j = force p n 0 (pt u v) j
/-- Local C³ regularity with norm bounds through order three. -/
def Smooth3 {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : ℝ) (f : D → Y) (x : D) :=
  ContDiffAt ℝ 3 f x ∧ ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i f x‖ ≤ C
/-- Height and field restrictions for the lower branch. -/ def InBranch (d : Bounds) (k : Critical) (v : X) :=
  |v 0| < d.V ∧ ‖tail v‖ < d.Z ∧ height k v ∈ Ico 0 d.H

/-- Lemma 3.1, including invariance, local exhaustiveness and isolation of the lower root. -/
def FrozenGraph (n : ℕ) (d : Bounds) (k : Critical) :=
  0 < d.c ∧ 0 < d.C ∧ p.ρ < d.A ∧ |ub p| < d.A ∧ 0 < d.H ∧ p.b < d.V ∧ 2*p.r < d.Z ∧
  (∀ z ∈ ballN n d.Z, let a₀ := k.af z
    |a₀| < d.A ∧ |a₀| + |bf k z| ≤ d.C*‖z‖^2 ∧ ∀ a : ℝ, |a| < d.A →
    Smooth3 d.C k.B (par a z) ∧ |k.B (par a z)| < d.V ∧
    d.c ≤ iteratedDeriv 2 (fun t => k.B (par t z)) a ∧
    (a ≠ a₀ → bf k z < k.B (par a z)) ∧ ∀ b : ℝ, |b| < d.V →
    let v := vOf b z
    let y := k.G (par a v)
    let u := surface k a v
    Smooth3 d.C k.G (par a v) ∧ DomDelta p y ∧ P n y = y ∧ y 0 = 0 ∧ (z = 0 → y = 0) ∧
    Regular p 0 (pt u v) ∧ (F p k a v = 0 ↔ b = k.B (par a z)) ∧
    (∀ j : ℕ, 0 < j → -μ p j * y j + force p n 0 (pt u v) j =
        deriv (fun t => k.G (par t v) j) a * F p k a v) ∧
    ∀ w : X, ‖w‖ < d.A → w 0 = a → Elliptic p n w v → w = u) ∧
  (∀ z ∈ ballN n d.Z, ∀ x ∈ Ico 0 (Real.sqrt d.H),
    k.factor (par x z) ∈ Icc d.c d.C ∧ ∀ z' ∈ ballN n d.Z, ∀ x' ∈ Ico 0 (Real.sqrt d.H),
      |k.factor (par x z) - k.factor (par x' z')| ≤ d.C * ‖par x z - par x' z'‖) ∧
  (∀ v, P n v = v → InBranch d k v → |aMinus k v| < d.A ∧ Elliptic p n (U k v) v ∧
    deriv (fun t => F p k t v) (aMinus k v) ≤ -d.c * Real.sqrt (height k v)) ∧
  U k (flat p.b) = flat (ub p) ∧ ∀ z ∈ ballN n (2*p.r),
    InBranch d k (atBase p z) ∧ 0 < height k (atBase p z) ∧ ContDiffAt ℝ 1 (U k) (atBase p z)

/-- Reduced slow field at first fold contact. -/ def contact (k : Critical) (w : W) := k.red w (k.T w)
/-- Fast mean at that contact. -/ def foldA (k : Critical) (w : W) := k.af (tail (contact k w))
/-- Slow-time solution of (2.9) from the actual entrance until the first zero of height. -/
def Reduced (n : ℕ) (d : Bounds) (k : Critical) (w : W) :=
  let T := k.T w
  let v := k.red w
  p.b/2 < T ∧ T < 2*p.b ∧ v 0 = atBase p w ∧ ContinuousOn v (Icc 0 T) ∧
  ContinuousOn (U k ∘ v) (Icc 0 T) ∧ height k (v T) = 0 ∧ |foldA k w| < p.ρ/4 ∧
  (∀ t ∈ Ico 0 T, 0 < height k (v t)) ∧
  ∃ H : ℝ → X, ContinuousOn H (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, InBranch d k (v t) ∧ P n (v t) = v t ∧ (v t) 0 = p.b - t ∧
      ∀ j, H t j = slow p n 0 (pt (U k (v t)) (v t)) j) ∧
    ∀ j, Heat (μ p j) 0 T (fun t => v t j) (fun t => H t j)
/-- Genuine frozen orbit ending at ρ and converging to the fold in backward time. -/
def Outgoing (n : ℕ) (d : Bounds) (k : Critical) (w : W) :=
  let v := contact k w
  let a₀ := foldA k w
  (∀ a ∈ Icc a₀ p.ρ, F p k a v ∈ Icc (d.c*(a-a₀)^2) (d.C*(a-a₀)^2)) ∧
  ∃ a : ℝ → ℝ, a 0 = p.ρ ∧ Tendsto a atBot (𝓝 a₀) ∧ ∀ s ≤ 0,
    a s ∈ Ioc a₀ p.ρ ∧ HasDerivAt a (F p k (a s) v) s ∧
    Mild p n 0 s 0 (fun t => pt (surface k (a t) v) v)

/-- Oriented arc on the closed unit interval. -/ abbrev Arc := unitInterval → E
/-- Traverse the reduced part by slow time, then the fast part by increasing fast mean. -/
def singularArc (k : Critical) (w : W) : Arc := fun s =>
  if s.val ≤ 1/2 then
    let v := k.red w (2*s.val*k.T w)
    pt (U k v) v
  else let v := contact k w
       let a := foldA k w + (2*s.val-1)*(p.ρ - foldA k w)
       pt (surface k a v) v
/-- One coherent singular family for the whole entrance ball at this rank. -/
def Singular (n : ℕ) (d : Bounds) (k : Critical) :=
  FrozenGraph p n d k ∧ ∀ w ∈ ballN n p.r,
    Reduced p n d k w ∧ Outgoing p n d k w ∧ Continuous (singularArc p k w)

/- Construction 5.2. All times here are fast. -/
/-- Common starting dimension from (6.1). -/ def J (e : ℝ) := Nat.ceil (Real.exp (p.B/e))
/-- The negative starting time −β. -/ def past (e : ℝ) := -((J p e : ℝ)^(-2*p.h-6))
/-- Terminal time for the mixed problems. -/ def last (e : ℝ) := 3*p.b/e
/-- Last chart observation time. -/ def horizon (e : ℝ) := 5*p.b/(2*e)
/-- Numerical smallness in (6.1), using the same C₀ as the estimates below. -/ def Separated (C₀ e : ℝ) :=
  (Real.exp (C₀/e))^10 * (J p e : ℝ)^(-(min p.h 1 - 1/2)) * Real.log (2*J p e) ≤ e^10
/-- The anchored scalar orbit with transverse passage and its specified left extension. -/
def Homogeneous (e C l t₀ : ℝ) (A : ℝ → ℝ) :=
  (∃! a, entryRoot p e a) ∧ |ai p e - ub p| ≤ C*e ∧ A 0 = ai p e ∧
  First A 0 t₀ p.ρ ∧ 0 < t₀ ∧ t₀ < horizon p e ∧ ∀ t ∈ Icc l t₀,
    HasDerivAt A (p.R.f (A t,clock p e t,e)) t ∧ e/C ≤ deriv A t
/-- A retained pair with slow mean removed. -/ def fluc (n : ℕ) (w : E) := retained n w ∧ bMean w = 0
/-- Equation (5.2) on the fluctuation pair. The slow zero row stays zero. -/
def extendedRhs (n : ℕ) (e t : ℝ) (w F₀ : E) :=
  let y := cutPoint p e t w
  Regular p e y ∧ ∀ j, F₀.fst j = force p n e y j ∧
    F₀.snd j = if j = 0 then 0 else e * slow p n e y j
/-- Mild evolution under the prefix cutoff. -/ def Extended (n : ℕ) (e l u : ℝ) (Y : Path) :=
  ∃ H, Evolution p n e l u Y H ∧ ∀ t ∈ Icc l u,
    fluc n (Y t) ∧ extendedRhs p n e t (Y t) (H t)
/-- Difference problem (5.9). Equal rates other than the prescribed row start at zero. -/
def Mixed (n : ℕ) (e τ : ℝ) (j : ℕ) (x : ℝ) (Z Y : Path) :=
  let l := past p e
  let u := last p e
  let boundary := fun a => if e * μ p j ≤ a then l else u
  (Y τ).snd j = x ∧
  (∀ k, keeps n k → (Y (boundary (μ p k))).fst k = 0 ∧
    (0 < k → k ≠ j → (Y (boundary (e * μ p k))).snd k = 0)) ∧
  ∃ F₁ F₂ : Path, ContinuousOn F₁ (Icc l u) ∧ ContinuousOn F₂ (Icc l u) ∧
    Evolution p n e l u Y (F₂ - F₁) ∧ ∀ t ∈ Icc l u,
      fluc n (Y t) ∧ extendedRhs p n e t (Z t) (F₁ t) ∧
      extendedRhs p n e t (Z t + Y t) (F₂ t)

/-- Starting paths, increments, chart, fixed-label exit, transported labels, orbit stops and hits. -/
structure Frame where
  start : W → Path
  inc : D → ℕ → Path
  ψ : Chart
  τ : W → ℝ
  lab : D → ℝ → W
  stop : D → ℝ
  inverse : W → W
  hit : W → ℝ → ℝ
/-- The uncorrected flow and its first hits. -/ structure Raw where
  flow : Chart
  exit : W → ℝ
  hit : W → ℝ → ℝ
/-- Common witnesses indexed by parameter and rank. Critical data are independent of ε. -/ structure Family where
  ε₀ : ℝ
  C₀ : ℝ
  crit : ℕ → Critical
  A : ℝ → ℝ → ℝ
  endA : ℝ → ℝ
  m : ℝ → ℕ → Frame
  raw : ℝ → ℕ → Raw

/-- A time strip in retained coordinates. -/
def cylinder (n : ℕ) (t r : ℝ) := {x : D | x.fst ∈ Icc 0 t ∧ x.snd ∈ ballN n r}
/-- Full time strip for comparing lifts. -/ def strip (t r : ℝ) := {x : D | x.fst ∈ Icc 0 t ∧ ‖x.snd‖ < r}
/-- The fixed starting label. -/ def low (e : ℝ) := clip (J p e)
/-- Remaining coordinates in full frequency indexing. -/ def high (e : ℝ) (w : W) := ext (w - low p e w)
/-- The starting path plus all increments strictly before j. -/ def prefixPath (e : ℝ) (m : Frame) (x : D) (j : ℕ) :=
  m.start (low p e x.snd) + ∑ i ∈ Finset.range j, m.inc x i
/-- Data at −β use the equilibrium at the unshifted entrance in (5.5). -/
def Starter (n : ℕ) (e : ℝ) (A : ℝ → ℝ) (k : Critical) (m : Frame) :=
  ∀ c ∈ ballN n (2*p.r), low p e c = c →
    Extended p n e (past p e) (last p e) (m.start c) ∧
    m.start c (past p e) = pt (U k (atBase p c) + flat (A (past p e) - ub p)) (ext c)
/-- Mixed increments and the observation sum (5.10). Only the forward paths are summed. -/
def Prescription (n : ℕ) (e : ℝ) (m : Frame) (x : D) :=
  let τ := x.fst
  let v := high p e x.snd
  let Z := m.start (low p e x.snd)
  let Y := m.inc x
  (∀ j, if J p e ≤ j ∧ keeps n j then
    let prob := Mixed p n e τ j (v j) (prefixPath p e m x j)
    prob (Y j) ∧ (∀ Y', prob Y' → EqOn Y' (Y j) (Icc (past p e) (last p e))) ∧
      (v j = 0 → Y j = 0)
    else Y j = 0) ∧
  fluc n (m.ψ x - pt 0 (flat (clock p e τ))) ∧
  HasSum (fun j => Y j τ - pt 0 (v j • axis j))
    (m.ψ x - pt 0 (flat (clock p e τ)) - Z τ - pt 0 v) ∧
  ∃ H : Path, Extended p n e τ (last p e) H ∧ H τ = m.ψ x - pt 0 (flat (clock p e τ)) ∧
    TendstoUniformlyOn (prefixPath p e m x) H atTop (Icc τ (last p e))
/-- Construction 5.2 on the enlarged ball, including every PDE increment. -/
def Construction (n : ℕ) (e : ℝ) (A : ℝ → ℝ) (k : Critical) (m : Frame) :=
  Starter p n e A k m ∧ ∀ x ∈ cylinder n (horizon p e) (2*p.r), Prescription p n e m x

/- Differentials of genuine charts and of their orthogonal lifts. -/
/-- Extend retained chart inputs by first projecting out the unused label coordinates. -/
def base (n : ℕ) (f : Chart) : Chart := fun x => f (par x.fst (clip n x.snd))
/-- Adjoin exactly the missing slow axes. -/ def lift (n : ℕ) (f : Chart) : Chart := fun x =>
  base n f x + pt 0 (ext (x.snd - clip n x.snd))
/-- Fixed-label stopping time on the common ball. -/ def duration (n : ℕ) (τ : W → ℝ) := fun w => τ (clip n w)
/-- Augmented chart normalized by its own fixed-label duration, as in (2.7). -/
def phi (n : ℕ) (m : Frame) : Chart := fun x =>
  lift n m.ψ (par (x.fst * duration n m.τ x.snd) x.snd)
/-- T is a left inverse and the reconstruction residual is orthogonal to the range. -/
def LeftNormal (A : Col) (T : Inv) :=
  (∀ v, T (A v) = v) ∧ ∀ w v, inner ℝ (w - A (T w)) (A v) = 0
/-- The inverse on the range extended by zero on its orthogonal complement. -/
def dagger (A : Col) : Inv := Classical.epsilon (LeftNormal A)
/-- Tangent projection for a split differential. -/ def proj (A : Col) : EndE := A.comp (dagger A)
/-- Validity of the chosen inverse and the split injection property. -/ def Split (A : Col) :=
  LeftNormal A (dagger A) ∧ dagger A ≠ 0 ∧ Function.Injective A ∧
  (LinearMap.range A.toLinearMap).ClosedComplemented
/-- Rank of the unaugmented differential, injective on active directions. -/ def FullRank (n : ℕ) (A : Col) :=
  let V := LinearMap.range A.toLinearMap
  V.ClosedComplemented ∧ (∀ x : D, clip n x.snd = x.snd → A x = 0 → x = 0) ∧
  if n = pde then ¬FiniteDimensional ℝ V else FiniteDimensional ℝ V ∧ Module.finrank ℝ V = n
/-- Embedding for the subspace topology, with a C¹ extension and split differential. -/
def Embedded (n : ℕ) (f : Chart) (S : Set D) :=
  IsEmbedding (S.domRestrict f) ∧ ∀ x ∈ S, retained n (f x) ∧
    ContDiffAt ℝ 1 (base n f) x ∧ FullRank n (fderiv ℝ (base n f) x)
/-- A common Lipschitz bound in both directions. -/ def BiLip (K : ℝ) (f : Chart) (S : Set D) :=
  ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ K*‖f x - f y‖ ∧ ‖f x - f y‖ ≤ K*‖x-y‖
/-- Uniform bounds on the lifted map, its differential and its inverse on the range. -/
def Controlled (K : ℝ) (f : Chart) (S : Set D) :=
  BiLip K f S ∧ ∀ x ∈ S, let A := fderiv ℝ f x
    ContDiffAt ℝ 1 f x ∧ Split A ∧ ‖A‖ ≤ K ∧ ‖dagger A‖ ≤ K
/-- The defining functional is a submersion in retained chart coordinates. -/
def RegularLevel (n : ℕ) (f : Chart) (x : D) (π : E → ℝ) :=
  ∃ v : D, clip n v.snd = v.snd ∧ fderiv ℝ (π ∘ base n f) x v = 1

/-- Closed in time through the fixed-label stop, open in labels. -/ def domain (n : ℕ) (τ : W → ℝ) :=
  {x : D | x.snd ∈ ballN n p.r ∧ x.fst ∈ Icc 0 (τ x.snd)}
/-- Stopped chart image in (2.6). -/ def manifold (n : ℕ) (m : Frame) := m.ψ '' domain p n m.τ
/-- Running coordinates from a given chart point. -/ def coord (m : Frame) (x : D) (t : ℝ) := par t (m.lab x t)
/-- Point of the chart at the transported label. -/ def orbit (m : Frame) (x : D) : Path := m.ψ ∘ coord m x
/-- Oriented solution from the entrance, run to its own first exit. -/ def gamma (m : Frame) (w : W) : Arc := fun s =>
  orbit m (par 0 w) (s.val * m.stop (par 0 w))
/-- Images over the open label ball. -/ def unionArcs (n : ℕ) (f : W → Arc) := ⋃ w ∈ ballN n p.r, Set.range (f w)
/-- Union of the actual entrance arcs in (2.6). -/ def reached (n : ℕ) (m : Frame) := unionArcs p n (gamma m)
/-- Union of the reduced and outgoing arcs. -/
def singularSet (n : ℕ) (k : Critical) := unionArcs p n (singularArc p k)
/-- Every point starts a unique forward solution in the set through first exit. -/
def Invariant (n : ℕ) (e : ℝ) (S : Set E) :=
  ∀ y ∈ S, ∃ u Y, Y 0 = y ∧ Stop p n e 0 u Y ∧ MapsTo Y (Icc 0 u) S
/-- Positive fixed-label and solution speeds at a regular exit. -/ def Speeds (n : ℕ) (e c : ℝ) (f : Chart) (x : D) :=
  RegularLevel n f x aMean ∧ c ≤ deriv (fun t => aMean (f (par t x.snd))) x.fst ∧
    c ≤ mode p p.R.f e (f x) 0
/-- Transport by distinguished rows (6.5) including the heat law when g vanishes. -/
def Propagates (n : ℕ) (e : ℝ) (m : Frame) (x : D) :=
  let I := Icc x.fst (horizon p e)
  m.lab x x.fst = x.snd ∧ ContinuousOn (m.lab x) I ∧
  (∀ t ∈ I, let z := m.lab x t
    clip n z = z ∧ ‖z‖ ≤ ‖x.snd‖ ∧ low p e z = low p e x.snd ∧
    ∀ j, J p e ≤ j → keeps n j →
      let h := high p e x.snd j
      let r := e * μ p j * (t-x.fst)
      high p e z j = (m.inc x j t).snd j ∧ |high p e z j| ≤ Real.exp (-r/2)*|h| ∧
      (p.R.g = 0 → high p e z j = Real.exp (-r)*h)) ∧
  Extended p n e x.fst (horizon p e) (fun t => orbit m x t - pt 0 (flat (clock p e t)))
/-- Embedding, first hits, transversality and forward containment through the true stop. -/
def LocalPassage (n : ℕ) (e c : ℝ) (m : Frame) :=
  Embedded n m.ψ (domain p n m.τ) ∧ Invariant p n e (manifold p n m) ∧
  reached p n m ⊆ manifold p n m ∧
  (∀ w ∈ ballN n p.r, let x := par 0 w
    RegularLevel n m.ψ x bMean ∧ ContDiffAt ℝ 1 (duration n m.τ) w ∧
    0 < m.τ w ∧ m.τ w < horizon p e ∧ aMean (m.ψ x) < 0 ∧
    First (fun t => aMean (m.ψ (par t w))) 0 (m.τ w) p.ρ ∧
    Speeds p n e c m.ψ (par (m.τ w) w) ∧ Continuous (gamma m w)) ∧
  ∀ x ∈ domain p n m.τ, let t := m.stop x
    ‖(m.ψ x).fst‖ < p.d ∧ ‖Q (m.ψ x).snd‖ < p.d ∧
    Propagates p n e m x ∧ t < horizon p e ∧ Stop p n e x.fst t (orbit m x) ∧
    MapsTo (coord m x) (Icc x.fst t) (domain p n m.τ) ∧ Speeds p n e c m.ψ (coord m x t)

/-- Physical entrance fluctuation in shifted coordinates. -/ def zEntry (m : Frame) (w : W) := tail (m.ψ (par 0 w)).snd
/-- Fast entrance field. -/ def uEntry (m : Frame) (w : W) := (m.ψ (par 0 w)).fst
/-- Graph over the physical slow input, using the inverse entrance label map. -/
def Hgraph (m : Frame) (z : W) := uEntry m (m.inverse z)
/-- Value plus derivative norm with inactive directions projected out. -/ def jet (n : ℕ) (f : W → X) (w : W) :=
  ‖f w‖ + ‖fderiv ℝ (f ∘ clip n) w‖
/-- Entire local level, inverse, domain and order-h C¹ estimates (2.8) and (6.3). -/
def EntryGraph (n : ℕ) (e C : ℝ) (k : Critical) (m : Frame) :=
  let B := ballN n p.r
  let Z := zEntry m '' B
  let V := U k ∘ atBase p
  let dz := zEntry m - id
  let du := uEntry m - V
  let dH := Hgraph m - V
  ballN n (p.r/2) ⊆ Z ∧ IsOpen (clip n ⁻¹' Z) ∧ zEntry m 0 = 0 ∧
  {y ∈ manifold p n m | bMean y = p.b} = (fun z => pt (Hgraph m z) (atBase p z)) '' Z ∧
  (∀ w ∈ B, m.inverse (zEntry m w) = w ∧ jet n dz w + jet n du w ≤ C*e ∧
    ‖fderiv ℝ (dz ∘ clip n) w‖ ≤ 1/4) ∧
  (∀ z ∈ Z, m.inverse z ∈ B ∧ zEntry m (m.inverse z) = z ∧
    ContDiffAt ℝ 1 (m.inverse ∘ clip n) z ∧ ContDiffAt ℝ 1 (Hgraph m ∘ clip n) z ∧
    ∀ y ∈ Z, ‖m.inverse z - m.inverse y‖ ≤ 4/3*‖z-y‖) ∧
  ∀ z ∈ ballN n (p.r/2), jet n dH z ≤ C*e ∧
    ∀ y ∈ ballN n (p.r/2), ‖Hgraph m z - Hgraph m y‖ ≤ C*‖z-y‖

/-- Proposition 4.2 for these graphs, with adjusted input and fast-time exit comparison. -/
def Tracking (S : Family) :=
  ∃ C > 0, ∃ c > 0, ∃ c' > 0, ∃ r' ∈ Ioo 0 (p.r/2), ∃ d₀ > 0,
  ∀ e ∈ Ioc 0 S.ε₀, ∀ n, let m := S.m e n
    ∀ z ∈ ballN n r', ∀ u, P n u = u →
    let d := ‖u - Hgraph m z‖
    d ≤ d₀ → ∃ z' ∈ ballN n (p.r/2), ∃ t Y,
      let x := par 0 (m.inverse z')
      let t' := m.stop x
      let Z := orbit m x
      Y 0 = pt u (atBase p z) ∧ Stop p n e 0 t Y ∧ Z 0 = pt (Hgraph m z') (atBase p z') ∧
      ‖z'-z‖ ≤ C * Real.sqrt e * d ∧
      (∀ s ∈ Icc 0 (min t t'), ‖Y s - Z s‖ ≤ C * Real.exp (-c*s) * d) ∧
      |t-t'| + ‖Y t - Z t'‖ ≤ C * Real.exp (-c'/e) * d

/-- Both fields have pointwise values in the affine neighborhood. -/
def InPatch (l : ℝ) (y : E) := ∀ s ∈ Icc (-p.L/2) (p.L/2),
  |field p y.fst s - ub p| < l ∧ |field p y.snd s - p.b| < l
/-- Affine admissibility for the entrance and a fixed positive slow-time strip. -/
def InitialStrip (S : Family) := Affine p → ∃ l > 0, AffinePatch p l ∧ ∃ a ∈ Ioo 0 (p.b/4),
  ∀ e ∈ Ioc 0 S.ε₀, ∀ n, ∀ w ∈ ballN n p.r, ∀ θ ∈ Icc 0 a,
    let v := (S.crit n).red w θ
    let m := S.m e n
    θ/e < m.τ w ∧ InPatch p l (pt (U (S.crit n) v) v) ∧ InPatch p l (m.ψ (par (θ/e) w))
/-- The zero label has exactly the chosen homogeneous passage at every rank. -/
def Anchored (S : Family) (e : ℝ) (m : Frame) :=
  m.τ 0 = S.endA e ∧ m.stop (par 0 0) = S.endA e ∧ ∀ t ∈ Icc 0 (S.endA e),
    m.lab (par 0 0) t = 0 ∧ m.ψ (par t 0) = pt (flat (S.A e t)) (flat (clock p e t))
/-- Uniform convergence of maps, differentials, inverses and orthogonal projections. -/
def UniformCharts (f : ℕ → Chart) (K : ℝ) (V : Set D) :=
  let A := fun n => fderiv ℝ (f n)
  (∀ n, Controlled K (f n) V) ∧ TendstoUniformlyOn f (f pde) atTop V ∧
    TendstoUniformlyOn A (A pde) atTop V ∧
    TendstoUniformlyOn (fun n => dagger ∘ A n) (dagger ∘ A pde) atTop V ∧
    TendstoUniformlyOn (fun n => proj ∘ A n) (proj ∘ A pde) atTop V
/-- For one fixed ε, a rank-independent inverse bound on both chart domains. -/
def FixedParameter (S : Family) (e : ℝ) :=
  ∃ K > 0, let m := S.m e
    UniformCharts (fun n => phi n (m n)) K (strip 1 p.r) ∧
    UniformCharts (fun n => lift n (m n).ψ) K (strip (horizon p e) (2*p.r)) ∧
    (∀ n, let V := cylinder n (horizon p e) (2*p.r)
      Embedded n (m n).ψ V ∧ BiLip K (m n).ψ V) ∧
    let f := fun n => duration n (m n).τ
    TendstoUniformlyOn f (f pde) atTop (ball 0 p.r) ∧
    TendstoUniformlyOn (fun n => fderiv ℝ (f n)) (fderiv ℝ (f pde)) atTop (ball 0 p.r)

/- Auxiliary estimates fixing the meaning of C₀ in (6.1). Only the finite list
used here is charged to C₀, with no such cost for the early chart time derivative. -/
/-- The positive exponent in (5.11). -/ def deltaH := min p.h 1 - 1/2
/-- Starting solution with the active low coordinates as inputs. -/
def starterMap (n : ℕ) (e : ℝ) (m : Frame) : Chart :=
  fun x => m.start (low p e (clip n x.snd)) x.fst
/-- Bounds for first variations, time derivatives and rank error in (5.7)–(5.8). -/
def StarterBounds (S : Family) (n : ℕ) (e E₀ : ℝ) :=
  let g := starterMap p n e (S.m e n)
  ∀ c ∈ ballN n (2*p.r), low p e c = c → ∀ t ∈ Icc (past p e) (last p e),
    let x := par t c
    let A := fderiv ℝ g x
    ContDiffAt ℝ 1 g x ∧ ‖A (par 1 0)‖ ≤ E₀*(1 + (J p e:ℝ)^2) ∧
    (1/2 ≤ t → ‖A (par 1 0)‖ ≤ E₀) ∧ ∀ i ∈ Icc (-p.h) p.h,
      (∀ w, ‖obs p i (A (par 0 w))‖ ≤ E₀ * ‖lower p i (ext w)‖) ∧
      (0 < n → ‖obs p i (g x - (S.m e pde).start c t)‖ ≤ E₀ * (n:ℝ)^(i-p.h-2))
/-- Mild solvability for arbitrary preceding paths and the two vector estimates of (5.12). -/
def OneStep (n : ℕ) (e E₀ C : ℝ) :=
  let I := Icc (past p e) (last p e)
  ∀ τ ∈ Icc 0 (horizon p e), ∀ j, J p e ≤ j → keeps n j → ∀ Z : Path,
    ContinuousOn Z I → (∀ t ∈ I, fluc n (Z t)) → ∀ x : ℝ,
    ∃ Y, Mixed p n e τ j x Z Y ∧ (∀ Y', Mixed p n e τ j x Z Y' → EqOn Y' Y I) ∧
      ∀ t ∈ I, let y := Real.exp (e * μ p j * (t-τ)) • Y t
        ‖y‖ ≤ C*|x| ∧ ∀ i ∈ Icc (-p.h) p.h, let d := (q p j)^((i-p.h)/2)*|x|
          ‖obs p i y‖ ≤ E₀*d ∧
          ‖obs p i (y - pt 0 (y.snd j • axis j))‖ ≤ E₀ * (j:ℝ)^(-min p.h 1) * d

/-- Remainder from row k onward, evaluated at the observation time. -/
def remainder (n : ℕ) (e : ℝ) (m : Frame) (k : ℕ) : Chart :=
  base n fun x =>
    let v := high p e x.snd
    m.ψ x - pt 0 (flat (clock p e x.fst)) - prefixPath p e m x k x.fst - pt 0 (v - P k v)
/-- Size, label-derivative and late-time bounds (5.14), (5.16). -/ def TailBounds (n : ℕ) (e E₀ : ℝ) (m : Frame) :=
  ∀ x ∈ cylinder n (horizon p e) (2*p.r), ∀ k, J p e ≤ k →
    let g := remainder p n e m k
    let A := fderiv ℝ g x
    let d := E₀ * (k:ℝ)^(-deltaH p) * Real.log (2*k)
    ContDiffAt ℝ 1 g x ∧ (1 ≤ x.fst → ‖A (par 1 0)‖ ≤ d) ∧
    ∀ i ∈ Icc (-p.h) p.h,
      ‖obs p i (g x)‖ ≤ E₀ * (k:ℝ)^(i-p.h-deltaH p) * ‖high p e x.snd‖ ∧
      ∀ v, ‖obs p i (A (par 0 v))‖ ≤ d * ‖lower p i (ext v)‖
/-- Common-label comparison in Lemma 5.5 with its supported-label improvement. -/
def PrefixComparison (S : Family) (n : ℕ) (e E₀ : ℝ) :=
  J p e ≤ n → ∀ x ∈ cylinder n (horizon p e) (2*p.r), ∀ i ∈ Icc (-p.h) p.h,
    let d := ‖obs p i ((S.m e n).ψ x - (S.m e pde).ψ x)‖
    d ≤ E₀ * (n:ℝ)^(i-p.h-1) ∧
    (∀ k, J p e ≤ k → 2*k ≤ n → clip k x.snd = x.snd → d ≤ E₀ * (n:ℝ)^(i-p.h-2))
/-- One exponential envelope for the indicated construction estimates at all ranks. -/ def Envelope (S : Family) :=
  0 < S.C₀ ∧ ∃ C > 0, ∀ e ∈ Ioc 0 S.ε₀, let E₀ := Real.exp (S.C₀/e)
    Separated p S.C₀ e ∧ ∀ n, StarterBounds p S n e E₀ ∧
      OneStep p n e E₀ C ∧ TailBounds p n e E₀ (S.m e n) ∧ PrefixComparison p S n e E₀

/-- Explicit reconstruction and the identity of the observed norms with (2.1). -/ def Scale : Prop :=
  (∀ u, Continuous (field p u) ∧ ∀ s, HasSum (fun j => coeff p u j * basis p j s) (field p u s)) ∧
  (∀ u j, mode p (fun x => x.1) 0 (pt u 0) j = u j) ∧
  (∀ n u j, P n u j = if keeps n j then u j else 0) ∧
  ∀ i ≤ p.h, ∀ u, (∀ j, lower p i u j = (q p j)^(i/2)*coeff p u j) ∧
    HasSum (fun j => (q p j)^i * (coeff p u j)^2) (‖lower p i u‖^2)
/-- Singular family, spectral interpretation, base root and small-parameter interval. -/ def Core (S : Family) :=
  Scale p ∧ S.ε₀ ∈ Ioo 0 (1/16) ∧ (∃! u, u ∈ rootWindow p ∧ p.R.f (u,p.b,0) = 0) ∧
  pb p < 0 ∧ qb p < 0 ∧ (∃ d, ∀ n, Singular p n d (S.crit n))
/-- Exact common construction and homogeneous anchoring, before the limit tests. -/ def Selection (S : Family) :=
  Core p S ∧ Envelope p S ∧ ∃ C > 0, ∀ e ∈ Ioc 0 S.ε₀,
    Homogeneous p e C (past p e) (S.endA e) (S.A e) ∧ ∀ n,
      Anchored p S e (S.m e n) ∧ Construction p n e (S.A e) (S.crit n) (S.m e n)
/-- All conclusions of Theorem A for one family. -/ def PartA (S : Family) :=
  Selection p S ∧ InitialStrip p S ∧ Tracking p S ∧
  (∃ c > 0, ∃ C > 0, ∀ e ∈ Ioc 0 S.ε₀, ∀ n,
    LocalPassage p n e c (S.m e n) ∧ EntryGraph p n e C (S.crit n) (S.m e n)) ∧
  ∀ e ∈ Ioc 0 S.ε₀, FixedParameter p S e

/- Point and ordered-arc distances, always without the additional axes. -/
/-- Nonempty bounded sets for Hausdorff distance. -/ def healthy (V : Set E) := V.Nonempty ∧ Bornology.IsBounded V
/-- Order-s Hausdorff distance. -/ def hd (s : ℝ) (V Z : Set E) := hausdorffDist (obs p s '' V) (obs p s '' Z)
/-- Oriented distance over increasing homeomorphisms of the unit interval. -/ def ordered (s : ℝ) (f g : Arc) :=
  sInf {z : ℝ | ∃ π : unitInterval ≃ₜ unitInterval, StrictMono π ∧
    z = sSup (Set.range fun t => ‖obs p s (f t) - obs p s (g (π t))‖)}
/-- Projected labels at finite rank and full labels for the PDE. -/ def matched (s : ℝ) (n : ℕ) (f g : W → Arc) :=
  sSup ((fun w => ordered p s (f (clip n w)) (g w)) '' ball (0 : W) p.r)
/-- Complete chart, reached set or matched oriented arcs. -/ inductive Comparison | whole | fromEntry | arcs
/-- Both set observations. Arcs use matched. -/ def points (n : ℕ) (m : Frame) : Comparison → Set E
  | .whole => manifold p n m
  | _ => reached p n m
/-- Pure truncation discrepancy in (2.11). -/ def rankError (S : Family) (s e : ℝ) (n : ℕ) : Comparison → ℝ
  | .arcs => matched p s n (gamma (S.m e n)) (gamma (S.m e pde))
  | i => hd p s (points p n (S.m e n) i) (points p pde (S.m e pde) i)
/-- Error to the singular PDE family in (2.12). -/ def totalError (S : Family) (s e : ℝ) (n : ℕ) : Comparison → ℝ
  | .arcs => matched p s n (gamma (S.m e n)) (singularArc p (S.crit pde))
  | i => hd p s (points p n (S.m e n) i) (singularSet p pde (S.crit pde))
/-- Power of the finite rank at fixed observation order. -/ def rankRate (s : ℝ) (n : ℕ) := (n:ℝ)^(s - p.h)
/-- Order of the intrinsic error. -/ def delay (e : ℝ) := e^(exponent p)
/-- Two-sided bounds with supplied positive uniform constants. -/ def Sharp (c C x r : ℝ) := c*r ≤ x ∧ x ≤ C*r
/-- Both two-sided comparisons and the exceptional strong-order PDE conclusion. -/ def Rates (S : Family) (s : ℝ) :=
  ∃ c > 0, ∃ C > 0, ∀ e ∈ Ioc 0 S.ε₀, ∀ i,
    (∀ n : ℕ, 0 < n → Sharp c C (rankError p S s e n i) (rankRate p s n) ∧
      Sharp c C (totalError p S s e n i) (delay p e + rankRate p s n)) ∧
    if s = p.h ∧ i = Comparison.whole then c ≤ totalError p S s e pde i
    else Sharp c C (totalError p S s e pde i) (delay p e)
/-- Exact sequential criterion at fixed s for each of the three errors. -/ def Vanishing (S : Family) (s : ℝ) :=
  ∀ i, ∀ e : ℕ → ℝ, ∀ N : ℕ → ℕ, (∀ j, e j ∈ Ioc 0 S.ε₀ ∧ 0 < N j) →
    (Tendsto (fun j => totalError p S s (e j) (N j) i) atTop (𝓝 0) ↔
      s < p.h ∧ Tendsto e atTop (𝓝[>] 0) ∧ Tendsto N atTop atTop)
/-- Finite-rank inner limit, both iterations and the product limit. -/ def SetLimits (S : Family) (s : ℝ) :=
  let sing := fun n => singularSet p n (S.crit n)
  ∀ i, i ≠ Comparison.arcs →
    (∀ n : ℕ, 0 < n →
      Tendsto (fun e => hd p s (points p n (S.m e n) i) (sing n)) (𝓝[>] 0) (𝓝 0)) ∧
    (s < p.h →
      (∀ e ∈ Ioc 0 S.ε₀, Tendsto (fun n => rankError p S s e n i) atTop (𝓝 0)) ∧
      Tendsto (fun e => totalError p S s e pde i) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun n => hd p s (sing n) (sing pde)) atTop (𝓝 0) ∧
      Tendsto (fun z : ℝ × ℕ => totalError p S s z.1 z.2 i)
        ((𝓝[>] 0) ×ˢ atTop) (𝓝 0))
/-- Sharp set and arc conclusions with uniform constants after fixing s. -/ def PartB (S : Family) :=
  (∀ n, healthy (singularSet p n (S.crit n)) ∧ ∀ e ∈ Ioc 0 S.ε₀,
    healthy (manifold p n (S.m e n)) ∧ healthy (reached p n (S.m e n))) ∧
  ∀ s ∈ Icc (-p.h) p.h, Rates p S s ∧ SetLimits p S s ∧ Vanishing p S s

/- Physical inputs, first hits, full (fast time, label) columns at those hits. -/
/-- Invert the projected physical input. -/ def entryCoord (n : ℕ) (m : Frame) (w : W) := par 0 (m.inverse (clip n w))
/-- Transported hit label with zero omitted components. -/ def current (n : ℕ) (m : Frame) (w : W) (α : ℝ) :=
  coord m (entryCoord n m w) (m.hit (clip n w) α)
/-- Full fast-time lift differentiated before hit evaluation. -/ def columns (n : ℕ) (m : Frame) (w : W) (α : ℝ) :=
  fderiv ℝ (lift n m.ψ) (current n m w α)
/-- Equality with the full tangent plus exactly the omitted slow axes. -/ def Adjoined (n : ℕ) (f : Chart) (x : D) :=
  let A := fderiv ℝ (lift n f) x
  let A₀ := fderiv ℝ (base n f) x
  Split A ∧ Set.range A = {y | ∃ v w, clip n w = 0 ∧ y = A₀ v + pt 0 (ext w)}
/-- First hits matched by physical inputs, including the PDE. -/ def Physical (n : ℕ) (m : Frame) :=
  ∀ w : W, ‖w‖ ≤ p.r/4 → ∀ α ∈ Icc 0 p.ρ,
    let z := clip n w
    let x := entryCoord n m w
    let t := m.hit z α
    let y := current n m w α
    x.snd ∈ ballN n p.r ∧ zEntry m x.snd = z ∧
    m.ψ x = pt (Hgraph m z) (atBase p z) ∧
    0 < t ∧ t ≤ m.stop x ∧ First (aMean ∘ orbit m x) 0 t α ∧
    y ∈ domain p n m.τ ∧ Adjoined n m.ψ y
/-- The projection gap and the relative inverse discrepancy are separate tests. -/ inductive Test | gap | relative
/-- Relative error with the larger operator norm in the denominator. -/ def drel (S T : Inv) := ‖S-T‖ / max ‖S‖ ‖T‖
/-- Pointwise operator errors. -/ def score (A B : Col) : Test → ℝ
  | .gap => ‖proj A - proj B‖
  | .relative => drel (dagger A) (dagger B)
/-- Compare the finite and infinite columns on the same physical input and level. -/
def discrepancy (S : Family) (i : Test) (e : ℝ) (n : ℕ) (α : ℝ) (w : W) :=
  score (columns n (S.m e n) w α) (columns pde (S.m e pde) w α) i
/-- Worst error on the physical inputs. -/ def worst (S : Family) (i : Test) (e : ℝ) (n : ℕ) (α : ℝ) (V : Set W) :=
  sSup (discrepancy S i e n α '' V)
/-- G or I on a closed h-ball, possibly a singleton. -/ def Z (S : Family) (i : Test) (e : ℝ) (n : ℕ) (α R : ℝ) :=
  worst S i e n α (closedBall 0 R)
/-- Positive widths with subquadratic logarithmic loss. -/ def Widths (c : ℕ → ℝ) :=
  (∀ j, 0 < j → 0 < c j) ∧
    Tendsto (fun j => max 0 (Real.log (1 / c j)) / (j:ℝ)^2) atTop (𝓝 0)
/-- Physical ball with all ordinary coefficient bounds of Theorem C. -/ def boxInputs (R : ℝ) (c : ℕ → ℝ) (e : ℝ) :=
  {w : W | ‖w‖ ≤ R ∧ ∀ j, 0 < j → |coeff p (ext w) j| ≤ c j * e^((4:ℝ)/3)}
/-- Uniform inner and iterated limits, also for 1 ≤ N < J. -/ def IteratedGap (S : Family) (V : ℝ → Set W) :=
  let G := fun e n α => worst S .gap e n α (V e)
  (∀ e ∈ Ioc 0 S.ε₀, TendstoUniformlyOn (G e) (fun _ => 0) atTop (Icc 0 p.ρ)) ∧
  (∀ n : ℕ, 0 < n →
    TendstoUniformlyOn (fun e => G e n) (fun _ => 1) (𝓝[>] 0) (Icc 0 p.ρ)) ∧
  TendstoUniformlyOn (fun e α => limUnder atTop (fun n => G e n α))
    (fun _ => 0) (𝓝[>] 0) (Icc 0 p.ρ) ∧
  TendstoUniformlyOn (fun n α => limUnder (𝓝[>] 0) (fun e => G e n α))
    (fun _ => 1) atTop (Icc 0 p.ρ) ∧
  ∀ δ > 0, ∀ᶠ e in 𝓝[>] 0, ∀ n ∈ Ioo 0 (J p e), ∀ α ∈ Icc 0 p.ρ, |G e n α - 1| < δ
/-- Pointwise bounds making the level and ball suprema finite. -/ def ScoreBounds (S : Family) :=
  ∀ e ∈ Ioc 0 S.ε₀, ∀ n, ∀ α ∈ Icc 0 p.ρ, ∀ w : W, ‖w‖ ≤ p.r/4 →
    discrepancy S .gap e n α w ∈ Icc 0 1 ∧ discrepancy S .relative e n α w ∈ Icc 0 2
/-- Both orders of the projection limit, also for filtered physical balls. -/ def PartC (S : Family) :=
  ScoreBounds p S ∧ (∀ e ∈ Ioc 0 S.ε₀, (∀ n, Physical p n (S.m e n)) ∧
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ α ∈ Icc 0 p.ρ, ∀ w : W, ‖w‖ ≤ p.r/4 →
      ‖dagger (columns n (S.m e n) w α) - dagger (columns pde (S.m e pde) w α)‖ < δ) ∧
  ∀ R ∈ Ioc 0 (p.r/4), IteratedGap p S (fun _ => closedBall 0 R) ∧
    ∀ c, Widths c → IteratedGap p S (boxInputs p R c)

/- Theorem 8.3. A separate entrance, with no observation-time correction. -/
/-- Exact translated elliptic entrance (8.12), rank by rank. -/ def translated (k : Critical) (e : ℝ) (w : W) :=
  pt (U k (atBase p w) + flat (ai p e - ub p)) (atBase p w)
/-- Stopped paths from the translated entrance. -/ def tube (n : ℕ) (m : Raw) := m.flow '' domain p n m.exit
/-- Actual solution from the prescribed raw datum. -/ def rawPath (m : Raw) (w : W) : Path := fun t => m.flow (par t w)
/-- True first hits at all ranks and finite-rank embedded tubes. -/ def RawPassage (S : Family) (e : ℝ) (n : ℕ) :=
  let m := S.raw e n
  healthy (tube p n m) ∧ m.exit 0 = S.endA e ∧
  (∀ t ∈ Icc 0 (S.endA e), rawPath m 0 t = pt (flat (S.A e t)) (flat (clock p e t))) ∧
  (∀ w ∈ ballN n p.r, let Y := rawPath m w
    Y 0 = translated p (S.crit n) e w ∧ 0 < m.exit w ∧ Stop p n e 0 (m.exit w) Y ∧
    (∀ α ∈ Icc 0 p.ρ, m.hit w α ∈ Ioc 0 (m.exit w) ∧ First (aMean ∘ Y) 0 (m.hit w α) α) ∧
    ∀ t ∈ Icc 0 (m.exit w), bMean (Y t) = clock p e t) ∧
  (0 < n → Embedded n m.flow (domain p n m.exit) ∧ Invariant p n e (tube p n m) ∧
    (∀ w ∈ ballN n p.r, RegularLevel n m.flow (par 0 w) bMean ∧
      RegularLevel n m.flow (par (m.exit w) w) aMean ∧ ContDiffAt ℝ 1 (duration n m.exit) w) ∧
    ∀ x ∈ domain p n m.exit, ContDiffAt ℝ 1 (lift n m.flow) x ∧ Adjoined n m.flow x)

/-- Any local extension at the entrance, in coordinates on an arbitrary closed subspace.
Only the germ, subspace topology and the *entire* local regular level are used here. -/
def EntranceGerm (k : Critical) (e : ℝ) (M : Set E) :=
  let y := translated p k e 0
  ∃ (V : Submodule ℝ E) (_ : IsClosed (V : Set E)) (f : V → E) (U : Set V) (O : Set E),
    f 0 = y ∧ IsOpen U ∧ 0 ∈ U ∧ IsOpen O ∧ y ∈ O ∧ M ∩ O ⊆ f '' U ∧
    IsEmbedding (U.domRestrict f) ∧
    (∀ v ∈ U, let L := fderiv ℝ f v
      ContDiffAt ℝ 1 f v ∧ Function.Injective L ∧ (LinearMap.range L.toLinearMap).ClosedComplemented) ∧
    (∃ v, fderiv ℝ (bMean ∘ f) 0 v = 1) ∧
    ∀ z ∈ O, bMean z = p.b → (z ∈ f '' U ↔ z ∈ M) ∧
      (z ∈ M ↔ z ∈ translated p k e '' ballN pde p.r)
/-- No local invariant PDE manifold with this full entrance germ. -/ def Obstruction (S : Family) (e : ℝ) :=
  ¬ ∃ M : Set E, Invariant p pde e M ∧
    MapsTo (rawPath (S.raw e pde) 0) (Icc 0 (S.endA e)) M ∧ EntranceGerm p (S.crit pde) e M

/-- Local form used in §8.3. This excludes even a germ carrying all nearby
raw trajectories for a common positive time, with no global chart requirement. -/
def NoLocalTube (S : Family) (e : ℝ) :=
  let m := S.raw e pde
  ¬ ∃ M : Set E, EntranceGerm p (S.crit pde) e M ∧ ∃ r ∈ Ioc 0 p.r, ∃ t > 0,
     ∀ w ∈ ballN pde r, t < m.exit w ∧ MapsTo (rawPath m w) (Icc 0 t) M

/-- Tangent projection before time or level substitution. -/ def rawProjection (n : ℕ) (m : Raw) (t : ℝ) (w : W) :=
  proj (fderiv ℝ (lift n m.flow) (par t (clip n w)))
/-- No operator-valued limit can give uniform convergence on the ball. -/ def Nonuniform (F₀ : ℕ → W → EndE) (R : ℝ) :=
  ¬ ∃ g : W → EndE, TendstoUniformlyOn F₀ g atTop (ball 0 R)
/-- Nonuniformity on small time neighborhoods and at each level. -/ def RawNonuniform (S : Family) (e : ℝ) :=
  let m := S.raw e
  (∀ t ∈ Ioo 0 (S.endA e), ∀ R > 0, ∃ r ∈ Ioc 0 (min R p.r),
    (∀ n w, ‖w‖ < r → t < (m n).exit (clip n w)) ∧
    Nonuniform (fun n => rawProjection n (m n) t) r) ∧
  ∀ α ∈ Icc 0 p.ρ, ∀ R ∈ Ioc 0 p.r,
    Nonuniform (fun n w => rawProjection n (m n) ((m n).hit (clip n w) α) w) R
/-- Two sharp unaugmented comparisons for the raw tubes. -/ def RawRates (S : Family) :=
  ∀ s ∈ Icc (-p.h) p.h, ∃ c > 0, ∃ C > 0, ∀ e ∈ Ioc 0 S.ε₀, ∀ n : ℕ, 0 < n →
    let T := fun k => tube p k (S.raw e k)
    Sharp c C (hd p s (T n) (T pde)) (rankRate p s n) ∧
    Sharp c C (hd p s (T n) (singularSet p pde (S.crit pde))) (delay p e + rankRate p s n)
/-- Affine strip condition for the uncorrected entrance. -/
def RawStrip (S : Family) := Affine p → ∃ l > 0, AffinePatch p l ∧ ∃ a ∈ Ioo 0 (p.b/4),
  ∀ e ∈ Ioc 0 S.ε₀, ∀ n, ∀ w ∈ ballN n p.r, ∀ θ ∈ Icc 0 a,
    let v := (S.crit n).red w θ
    θ/e < (S.raw e n).exit w ∧ InPatch p l (pt (U (S.crit n) v) v) ∧
      InPatch p l (rawPath (S.raw e n) w (θ/e))
/-- All three statements of Theorem 8.3, with the separate local obstruction. -/ def Part83 (S : Family) :=
  Core p S ∧ (∀ n, healthy (singularSet p n (S.crit n))) ∧ RawStrip p S ∧ RawRates p S ∧
  ∃ C > 0, ∀ e ∈ Ioc 0 S.ε₀, Homogeneous p e C 0 (S.endA e) (S.A e) ∧
    (∀ n, RawPassage p S e n) ∧ Obstruction p S e ∧ NoLocalTube p S e ∧ RawNonuniform p S e

/- Proposition 10.4 and the rank scale. A positive eventual margin includes liminf = +∞. -/
/-- Rate μ of the last starting mode. At length π it is (J−1)². -/ def M (e : ℝ) := μ p (J p e - 1)
/-- Any positive joint sequence with finite ranks, without a rate relation. -/ def Joint (e : ℕ → ℝ) (N : ℕ → ℕ) :=
  (∀ j, 0 < e j ∧ 0 < N j) ∧ Tendsto e atTop (𝓝[>] 0) ∧ Tendsto N atTop atTop
/-- Scaled logarithm of the finite rank. -/ def ratio (e : ℕ → ℝ) (N : ℕ → ℕ) (j : ℕ) := Real.log (N j) / M p (e j)
/-- Positive eventual margin for the liminf. -/ def Above (x : ℕ → ℝ) (b : ℝ) := ∃ δ > 0, ∀ᶠ j in atTop, b+δ ≤ x j
/-- Strict threshold on the ratio scaled by 2h+2. -/ def StrictRank (e : ℕ → ℝ) (N : ℕ → ℕ) (b : ℝ) :=
  Above (fun j => (2*p.h+2)*ratio p e N j) b
/-- Largest age on a physical ball. -/ def theta (S : Family) (R : ℝ) := sSup ((S.crit pde).T '' closedBall 0 R)
/-- Supremum over all levels including 0 and ρ. -/ def allLevels (S : Family) (i : Test) (e : ℝ) (n : ℕ) (R : ℝ) :=
  sSup ((fun α => Z S i e n α R) '' Icc 0 p.ρ)
/-- Resolution on one fixed ball. -/ def Resolves (S : Family) (i : Test) (e : ℕ → ℝ) (N : ℕ → ℕ) (R : ℝ) :=
  Tendsto (fun j => allLevels p S i (e j) (N j) R) atTop (𝓝 0)
/-- Proposition 10.4 for one reaction pair, including its g = 0 clause. -/ def Sufficient (S : Family) :=
  ∃ C > 0, ∀ R ∈ Ioc 0 (p.r/4), |theta S R - p.b| ≤ C*R^2 ∧
    ∀ e N, Joint e N → (StrictRank p e N (theta S R) ∨ (p.R.g = 0 ∧ Above (ratio p e N) 0)) →
      Tendsto (fun j => sSup ((fun α => Z S .gap (e j) (N j) α R +
        Z S .relative (e j) (N j) α R) '' Icc 0 p.ρ)) atTop (𝓝 0)

/-- Quantifiers for each sufficiently small pair of positive, independently fixed sections.
All analytic objects and estimates, including the critical family, are outputs. -/
def LocalResult (P₀ : Data → Family → Prop) : Prop :=
  ∀ (h L : ℝ), 1/2 < h → 0 < L → ∀ R, Admissible R → ∀ χ, Cutoff χ →
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)),
      ∃ C₀ > 0, ∀ᶠ B : ℝ in atTop, 1 ≤ B ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
        ∃ S : Family, S.C₀ = C₀ ∧ P₀ ⟨h,L,R,χ,d,s.1,s.2,B,r⟩ S
/-- One choice works simultaneously in all three theorems. -/ def ABC (S : Family) := PartA p S ∧ PartB p S ∧ PartC p S
/-- Existence, local invariance, tracking and augmented C¹ convergence. -/ def TheoremA : Prop := LocalResult PartA
/-- A and both sharp set comparisons. -/ def TheoremB : Prop := LocalResult (fun q₀ S => PartA q₀ S ∧ PartB q₀ S)
/-- A single family realizes A, B and the noncommuting tangent limits. -/ def TheoremC : Prop := LocalResult ABC
/-- Rank bound on the same charts. -/ def Proposition10_4 : Prop := LocalResult (fun a S => ABC a S ∧ Sufficient a S)
/-- Prescribed entrance for every reaction pair. The unused χ, d and B slots are zero. -/ def Theorem8_3 : Prop :=
  ∀ h L : ℝ, 1/2 < h → 0 < L → ∀ R, Admissible R →
    ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)), ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∃ S, Part83 ⟨h,L,R,0,0,s.1,s.2,0,r⟩ S

/- The smooth class in §10.7. No common bound on all derivatives is imposed. -/
/-- Model f = u² − v − av² and g = 0. -/ def quadratic (a : ℝ) : Reaction := ⟨fun x => x.1^2 - x.2.1 - a*x.2.1^2, 0⟩
/-- Relative finite-order Cᵐ neighborhood on a fixed local cube. -/ def Near (l : ℕ) (b δ : ℝ) (F₁ F₂ : Reaction) :=
  SmoothOnBox F₁ b ∧ ∀ x ∈ closedBall (0 : ℝ × ℝ × ℝ) b, ∀ k ≤ l,
    ‖iteratedFDeriv ℝ k (F₁.f - F₂.f) x‖ + ‖iteratedFDeriv ℝ k (F₁.g - F₂.g) x‖ < δ
/-- Class containing neighborhoods of both model pairs relative to (2.2). -/ def Rich (l : ℕ) (K : Set Reaction) :=
  (∀ F₁ ∈ K, Admissible F₁) ∧ ∃ m ≥ l, ∃ b > 0, ∃ δ > 0, ∀ F₁, Admissible F₁ →
    Near m b δ F₁ (quadratic 0) ∨ Near m b δ F₁ (quadratic 2) → F₁ ∈ K
/-- Finite-order derivative budget on a local cube. -/ def Budget (l : ℕ) (b C : ℝ) (R : Reaction) :=
  0 < b ∧ 0 < C ∧ SmoothOnBox R b ∧ ∀ x ∈ closedBall (0 : ℝ × ℝ × ℝ) b, ∀ k ≤ l,
    ‖iteratedFDeriv ℝ k R.f x‖ + ‖iteratedFDeriv ℝ k R.g x‖ ≤ C

/-- Thresholds are chosen before the class. Inputs are only cutoff and finite norm data,
then the cutoff radius and the two sections. Each member may certify its own bounds. -/
structure Windows where
  cutMax : (ℝ → ℝ) → ℝ → ℝ → ℝ
  sectionMax : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ
  minB : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
/-- The sufficient ranges have positive widths for every finite budget. -/ def Positive (w : Windows) :=
  ∀ χ, Cutoff χ → ∀ b > 0, ∀ C > 0, 0 < w.cutMax χ b C ∧
    ∀ d ∈ Ioo 0 (w.cutMax χ b C), 0 < w.sectionMax χ b C d
/-- Sufficient cutoff, section and rank window from reaction data. -/ def Fits (l : ℕ) (w : Windows) :=
  Cutoff p.χ ∧ 1 ≤ p.B ∧ ∃ b C, Budget l b C p.R ∧
    p.d ∈ Ioo 0 (w.cutMax p.χ b C) ∧ p.b ∈ Ioo 0 (w.sectionMax p.χ b C p.d) ∧
    p.ρ ∈ Ioo 0 (w.sectionMax p.χ b C p.d) ∧ w.minB p.χ b C p.d p.b p.ρ ≤ p.B

/-- Fixed constant for the boundary argument. -/ def A₀ : ℝ := 1/50
/-- Embedding and (3.2) tested on finite second inputs, dense in each order. -/ def AlgebraBound (C : ℝ) :=
  1 ≤ C ∧ (∀ u s, |field p u s| ≤ C*‖u‖) ∧
  ∀ i ∈ Icc (-p.h) p.h, ∀ u v : X, (∃ n : ℕ, 0 < n ∧ P n v = v) →
    let a := fun j => mode p (fun x => x.1*x.2.1) 0 (pt u v) j
    Memℓp a 2 ∧ ‖lower p i (pack a)‖ ≤ C*‖u‖*‖lower p i v‖
/-- Conditions (A.0) and strict homogeneous size margins. -/ def SectionMargins (C : ℝ) :=
  let γ := 2 * Real.sqrt (p.b + 2*p.b^2)
  5*C*γ/A₀ < 1/2 ∧ γ*(2*(2*(5/A₀)^2+4))/(1.79*A₀) < 1 ∧
  4*C*max (γ/2) p.ρ < A₀/100 ∧ 1 + 4*p.b < 2
/-- Through a larger exit the anchored orbit keeps a fixed positive margin. -/ def Enlarged (C : ℝ) (S : Family) :=
  ∃ ρ' > p.ρ, ∃ δ > 0, ∀ e ∈ Ioc 0 S.ε₀, ∃ t ∈ Ioo (S.endA e) (horizon p e),
    First (S.A e) 0 t ρ' ∧ ∀ s ∈ Icc (past p e) t,
      HasDerivAt (S.A e) (p.R.f (S.A e s,clock p e s,e)) s ∧
      4*C*|S.A e s| ≤ A₀/100 - δ ∧ |1 + 4*clock p e s| ≤ 2 - δ

/-- Local scalar tests on a frozen box containing both sections, before varying the fields. -/ def Sections :=
  0 < p.b ∧ 0 < p.ρ ∧ max |ub p| p.ρ < p.d ∧
  (∃! u, u ∈ rootWindow p ∧ p.R.f (u,p.b,0) = 0) ∧ pb p < 0 ∧ qb p < 0 ∧
  (∀ᶠ e in 𝓝[>] (0:ℝ), ∃! u, entryRoot p e u) ∧
  ∃ A > max |ub p| p.ρ, ∃ V > p.b, ∃ rate > 0, 5*rate < μ p 1 ∧ ∃ b : ℝ → ℝ,
    ∀ a ∈ Icc (-A) A, |b a| < V ∧ ContDiffAt ℝ 2 b a ∧ 0 < iteratedDeriv 2 b a ∧
    ∀ v ∈ Icc (-V) V, ContDiffAt ℝ ∞ p.R.f (a,v,0) ∧ ContDiffAt ℝ ∞ p.R.g (a,v,0) ∧
      |deriv (fun u => p.R.f (u,v,0)) a| < rate ∧ (p.R.f (a,v,0) = 0 ↔ v = b a) ∧
      (v = b a ∨ (0 ≤ a ∧ v = 0) → deriv (fun z => p.R.f (a,z,0)) v < 0)
/-- The actual cutoff range, including limit points of finite inputs, lies in the smooth region. -/ def CutRange :=
  Cutoff p.χ ∧ 0 < p.d ∧ ∃ e₀ > 0,
  ∀ y ∈ closure {x | ∃ e ∈ Ioc 0 e₀, ∃ t ∈ Icc (past p e) (last p e), ∃ n : ℕ, 0 < n ∧
    ∃ w, fluc n w ∧ ∃ s ∈ Icc (-p.L/2) (p.L/2), let z := cutPoint p e t w
      x = (field p z.fst s, field p z.snd s, e)},
    ContDiffAt ℝ ∞ p.R.f y ∧ ContDiffAt ℝ ∞ p.R.g y
/-- Scalar Gronwall factor on a possible exceptional fast row of (5.13), in its own direction. -/
def RowCost (n : ℕ) (e E₀ ζ : ℝ) :=
  let I := Icc (past p e) (last p e)
  ∀ j ∈ Ico (J p e) n, ∀ k < n, let diff := μ p k - e * μ p j
    |diff| < ζ*e*j → ∀ Z : Path, ContinuousOn Z I → (∀ t ∈ I, fluc n (Z t)) →
    ∀ l ∈ I, ∀ u ∈ I, (if 0 ≤ diff then l ≤ u else u ≤ l) →
      let f := fun t (x : ℝ) => force p n e (cutPoint p e t (Z t + pt (x • axis k) 0)) k
      ∃ D₀ : ℝ → ℝ, (∀ t ∈ I, HasDerivAt (f t) (D₀ t) 0) ∧
        IntervalIntegrable (fun t => D₀ t - diff) volume l u ∧
        Real.exp (∫ t in l..u, (D₀ t - diff)) ≤ E₀
/-- A priori vector inequalities (5.12) on a finite mixed problem, with arbitrary previous path. -/
def StepCost (n : ℕ) (e E₀ C : ℝ) :=
  let I := Icc (past p e) (last p e)
  ∀ τ ∈ Icc 0 (horizon p e), ∀ j ∈ Ico (J p e) n, ∀ Z : Path,
    ContinuousOn Z I → (∀ t ∈ I, fluc n (Z t)) → ∀ x Y, Mixed p n e τ j x Z Y →
    ∀ t ∈ I, let y := Real.exp (e * μ p j * (t-τ)) • Y t
      ‖y‖ ≤ C*|x| ∧ ∀ i ∈ Icc (-p.h) p.h, let d := (q p j)^((i-p.h)/2)*|x|
        ‖obs p i y‖ ≤ E₀*d ∧
        ‖obs p i (y - pt 0 (y.snd j • axis j))‖ ≤ E₀ * (j:ℝ)^(-min p.h 1) * d
/-- Trial data for (5.5), (5.9) and the finite sum (5.10). Only start, inc and ψ are read. -/
def Trial (n : ℕ) (e η : ℝ) (A : ℝ → ℝ) (m : Frame) :=
  (∀ c ∈ ballN n (2*p.r), low p e c = c →
    let z := m.start c (past p e)
    let u := z.fst - flat (A (past p e) - ub p)
    Extended p n e (past p e) (last p e) (m.start c) ∧ z.snd = ext c ∧
      ‖u - flat (ub p)‖ < η ∧ Elliptic p n u (atBase p c) ∧
      ∀ t ∈ Icc (past p e) (last p e), ContDiffAt ℝ 1 (starterMap p n e m) (par t c)) ∧
  ∀ x ∈ cylinder n (horizon p e) (2*p.r),
    (∀ j, if j ∈ Ico (J p e) n then
      Mixed p n e x.fst j (high p e x.snd j) (prefixPath p e m x j) (m.inc x j)
      else m.inc x j = 0) ∧
    m.ψ x = pt 0 (flat (clock p e x.fst)) + prefixPath p e m x n x.fst ∧
    ∀ k, J p e ≤ k → ContDiffAt ℝ 1 (remainder p n e m k) x
/-- Finite tests of (5.7), (5.8), (5.14), (5.16), (5.23). Compare only identical retained inputs. -/
def PrefixCost (n : ℕ) (e E₀ : ℝ) (m m' : Frame) :=
  TailBounds p n e E₀ m ∧
  (∀ c ∈ ballN n (2*p.r), low p e c = c → ∀ t ∈ Icc (past p e) (last p e),
    let A := fderiv ℝ (starterMap p n e m) (par t c)
    ‖A (par 1 0)‖ ≤ E₀*(1 + (J p e:ℝ)^2) ∧ (1/2 ≤ t → ‖A (par 1 0)‖ ≤ E₀) ∧
    ∀ i ∈ Icc (-p.h) p.h,
      (∀ w, ‖obs p i (A (par 0 w))‖ ≤ E₀ * ‖lower p i (ext w)‖) ∧
      ‖obs p i (m.start c t - m'.start c t)‖ ≤ 2*E₀*(n:ℝ)^(i-p.h-2)) ∧
  (J p e ≤ n → ∀ x ∈ cylinder n (horizon p e) (2*p.r), ∀ i ∈ Icc (-p.h) p.h,
    let d := ‖obs p i (m.ψ x - m'.ψ x)‖
    d ≤ 2*E₀*(n:ℝ)^(i-p.h-1) ∧
    ∀ k, J p e ≤ k → 2*k ≤ n → clip k x.snd = x.snd → d ≤ 2*E₀*(n:ℝ)^(i-p.h-2))
/-- Charge one exponent across all positive finite ranks and all small radii. -/ def FiniteCosts :=
  1 ≤ p.B ∧ ∃ C₀ > 0, ∃ C > 0, ∃ η > 0, ∃ ζ > 0,
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      let a := { p with r := r }
      let E₀ := Real.exp (C₀/e)
      Separated a C₀ e ∧ ∀ n : ℕ, 0 < n → RowCost a n e E₀ ζ ∧ StepCost a n e E₀ C ∧
      ∀ A : ℝ → ℝ, entryRoot a e (A 0) →
        (∀ t ∈ Icc (past a e) 0, HasDerivAt A (a.R.f (A t,clock a e t,e)) t) →
        ∀ m, Trial a n e η A m → ∀ k ≥ n, ∀ m', Trial a k e η A m' → PrefixCost a n e E₀ m m'
/-- Common choices can be checked on any representative differing only by a slow constant. -/ def Available :=
  Admissible p.R ∧ ∃ g : Scalar, ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧
    (∀ x, p.R.g x = g x + c x.2.2) ∧
    let a := { p with R := ⟨p.R.f,g⟩ }
    Sections a ∧ CutRange a ∧ FiniteCosts a
/-- Identical sections and exponent. Cutoff, scale, estimates and radii may differ. -/
def Shared (h b ρ B : ℝ) (K : Set Reaction) (P₀ : Reaction → Data) :=
  ∀ R ∈ K, let a := P₀ R
    a.R = R ∧ a.h = h ∧ a.L = Real.pi ∧ a.b = b ∧ a.ρ = ρ ∧ a.B = B
/-- Eligibility in §10.7. The actual neighborhood order is existential and finite in Rich. -/
def Common (h b ρ B C : ℝ) (l : ℕ) (K : Set Reaction) (P₀ : Reaction → Data) :=
  Rich l K ∧ Shared h b ρ B K P₀ ∧ SectionMargins (P₀ (quadratic 2)) C ∧ ∀ R ∈ K, Available (P₀ R)
/-- The finite norm windows suffice, including a rich nonempty instance at those windows. -/
def WindowSupply (h C : ℝ) :=
  ∃ l : ℕ, 3 ≤ l ∧ ∃ w : Windows, Positive w ∧
    (∀ R, Admissible R → ∃ b D, Budget l b D R) ∧
    (∀ a : Data, a.h = h → a.L = Real.pi → Admissible a.R → Fits a l w →
      Sections a ∧ CutRange a ∧ FiniteCosts a ∧ SectionMargins a C) ∧
    ∃ b ρ B K P₀, Common h b ρ B C l K P₀ ∧
      (∀ R ∈ K, Fits (P₀ R) l w) ∧ quadratic 0 ∈ K ∧ quadratic 2 ∈ K
/-- Quadratic fast reaction with feedback ν(ε)v² flat at ε = 0. -/ def FlatPair (R : Reaction) :=
  R.f = (quadratic 2).f ∧ ∃ ν : ℝ → ℝ, ContDiff ℝ ∞ ν ∧ (∀ j, iteratedDeriv j ν 0 = 0) ∧
    ∀ x : ℝ × ℝ × ℝ, R.g x = ν x.2.2 * x.2.1^2
/-- Proposition A.1, with one subsequence and one smooth pair for all small radii. -/
def Boundary (K : Set Reaction) (P₀ : Reaction → Data) (S : Reaction → Family) :=
  let a := P₀ (quadratic 2)
  ∀ e N, Joint e N → ∀ d > 0, Tendsto (ratio a e N) atTop (𝓝 d) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R ∈ K, FlatPair R ∧ ∃ r ∈ Ioc 0 ((P₀ R).r/4),
      ∀ r' ∈ Ioc 0 r, a.b < theta (S R) r' ∧
      ((2*a.h+2)*d < theta (S R) r' →
        Tendsto (fun j => Z (S R) .gap (e (φ j)) (N (φ j)) a.ρ r') atTop (𝓝 1) ∧
        Above (fun j => Z (S R) .relative (e (φ j)) (N (φ j)) a.ρ r') 0)
/-- The two equivalences of Theorem 10.6 for fixed sections and charts. -/
def Criterion (K : Set Reaction) (P₀ : Reaction → Data) (S : Reaction → Family) :=
  let a := P₀ (quadratic 2)
  ∀ e N, Joint e N → ∀ i : Test,
    ((∀ R ∈ K, ∃ r ∈ Ioc 0 ((P₀ R).r/4), Resolves (P₀ R) (S R) i e N r) ↔
      StrictRank a e N a.b)

/-- The scalar tests of Sections on a box strictly containing both field ranges. -/
def FieldMargins (C Y : ℝ) (d : Bounds) :=
  ∃ A > d.A + C*Y, ∃ V > d.V + C*d.Z, ∃ rate > 0, 5*rate < μ p 1 ∧ ∃ b : ℝ → ℝ,
    ∀ a ∈ Icc (-A) A, |b a| < V ∧ ContDiffAt ℝ 2 b a ∧ 0 < iteratedDeriv 2 b a ∧
    ∀ v ∈ Icc (-V) V, ContDiffAt ℝ ∞ p.R.f (a,v,0) ∧ ContDiffAt ℝ ∞ p.R.g (a,v,0) ∧
      |deriv (fun u => p.R.f (u,v,0)) a| < rate ∧ (p.R.f (a,v,0) = 0 ↔ v = b a) ∧
      (v = b a ∨ (0 ≤ a ∧ v = 0) → deriv (fun z => p.R.f (a,z,0)) v < 0)
/-- Lemma 3.1 at fixed sections. The graph and every competing equilibrium use the same fluctuation ball. -/
def SectionGraph (Y : ℝ) (n : ℕ) (d : Bounds) (k : Critical) :=
  0 < d.c ∧ 0 < d.C ∧ p.ρ < d.A ∧ |ub p| < d.A ∧ 0 < d.H ∧ p.b < d.V ∧ 2*p.r < d.Z ∧
  (∀ z ∈ ballN n d.Z, let a₀ := k.af z
    |a₀| < d.A ∧ |a₀| + |bf k z| ≤ d.C*‖z‖^2 ∧ ∀ a : ℝ, |a| < d.A →
    Smooth3 d.C k.B (par a z) ∧ |k.B (par a z)| < d.V ∧
    d.c ≤ iteratedDeriv 2 (fun t => k.B (par t z)) a ∧
    (a ≠ a₀ → bf k z < k.B (par a z)) ∧ ∀ b : ℝ, |b| < d.V →
    let v := vOf b z
    let y := k.G (par a v)
    let u := surface k a v
    Smooth3 d.C k.G (par a v) ∧ DomDelta p y ∧ P n y = y ∧ y 0 = 0 ∧ ‖y‖ < Y ∧ (z = 0 → y = 0) ∧
    Regular p 0 (pt u v) ∧ (F p k a v = 0 ↔ b = k.B (par a z)) ∧
    (∀ j : ℕ, 0 < j → -μ p j * y j + force p n 0 (pt u v) j =
        deriv (fun t => k.G (par t v) j) a * F p k a v) ∧
    ∀ w : X, ‖Q w‖ < Y → w 0 = a → Elliptic p n w v → w = u) ∧
  (∀ z ∈ ballN n d.Z, ∀ x ∈ Ico 0 (Real.sqrt d.H),
    k.factor (par x z) ∈ Icc d.c d.C ∧ ∀ z' ∈ ballN n d.Z, ∀ x' ∈ Ico 0 (Real.sqrt d.H),
      |k.factor (par x z) - k.factor (par x' z')| ≤ d.C * ‖par x z - par x' z'‖) ∧
  (∀ v, P n v = v → InBranch d k v → |aMinus k v| < d.A ∧ Elliptic p n (U k v) v ∧
    deriv (fun t => F p k t v) (aMinus k v) ≤ -d.c * Real.sqrt (height k v)) ∧
  U k (flat p.b) = flat (ub p) ∧ ∀ z ∈ ballN n (2*p.r),
    InBranch d k (atBase p z) ∧ 0 < height k (atBase p z) ∧ ContDiffAt ℝ 1 (U k) (atBase p z)
/-- The same reduced path and outgoing orbit at fixed sections. -/
def SectionSingular (Y : ℝ) (n : ℕ) (d : Bounds) (k : Critical) :=
  SectionGraph p Y n d k ∧ ∀ w ∈ ballN n p.r,
    Reduced p n d k w ∧ Outgoing p n d k w ∧ Continuous (singularArc p k w)
/-- One graph box and one positive fluctuation radius for the PDE and all finite ranks. -/
def SectionCore (C : ℝ) (S : Family) :=
  Scale p ∧ S.ε₀ ∈ Ioo 0 (1/16) ∧ (∃! u, u ∈ rootWindow p ∧ p.R.f (u,p.b,0) = 0) ∧
  pb p < 0 ∧ qb p < 0 ∧
    ∃ d, ∃ Y > 0, FieldMargins p C Y d ∧ ∀ n, SectionSingular p Y n d (S.crit n)
/-- Construction 5.2 with the preceding critical data. -/
def SectionSelection (Cₕ : ℝ) (S : Family) :=
  SectionCore p Cₕ S ∧ Envelope p S ∧ ∃ C > 0, ∀ e ∈ Ioc 0 S.ε₀,
    Homogeneous p e C (past p e) (S.endA e) (S.A e) ∧ ∀ n,
      Anchored p S e (S.m e n) ∧ Construction p n e (S.A e) (S.crit n) (S.m e n)
/-- All passage, tracking and convergence clauses of PartA at the fixed sections. -/
def SectionA (Cₕ : ℝ) (S : Family) :=
  SectionSelection p Cₕ S ∧ InitialStrip p S ∧ Tracking p S ∧
  (∃ c > 0, ∃ C > 0, ∀ e ∈ Ioc 0 S.ε₀, ∀ n,
    LocalPassage p n e c (S.m e n) ∧ EntryGraph p n e C (S.crit n) (S.m e n)) ∧
  ∀ e ∈ Ioc 0 S.ε₀, FixedParameter p S e
/-- One family throughout the three conclusions. -/
def SectionABC (C : ℝ) (S : Family) := SectionA p C S ∧ PartB p S ∧ PartC p S
/-- Output on the original member with the fixed sections. -/ def Realizes (C C₀ : ℝ) (S : Family) :=
  S.C₀ = C₀ ∧ SectionABC p C S ∧ Sufficient p S ∧ (p.R.f = (quadratic 2).f → Enlarged p C S)
/-- One admissible set of choices already gives the associated selection, independent of richness. -/
def Individual (h C : ℝ) :=
  ∀ a : Data, a.h = h → a.L = Real.pi → SectionMargins a C → Available a →
    ∃ C₀ > 0, ∀ η > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), let q₀ := { a with r := r }
      ∃ S, Realizes q₀ C C₀ S ∧ ∀ e ∈ Ioc 0 S.ε₀, ∀ n : ℕ, 0 < n → Trial q₀ n e η (S.A e) (S.m e n)
/-- The same sections and J precede every sequence, subsequence, test and test radius. -/ def Theorem10_6 : Prop :=
  ∀ h : ℝ, 1/2 < h →
    let good := fun C => ∀ a : Data, a.h = h → a.L = Real.pi → AlgebraBound a C
    (∃ C ≥ 1, good C) ∧ ∀ C ≥ 1, good C →
      WindowSupply h C ∧ Individual h C ∧
      ∀ l : ℕ, 3 ≤ l → ∀ b ρ B K P₀, Common h b ρ B C l K P₀ →
        ∃ C₀ r₀ : Reaction → ℝ, (∀ R ∈ K, 0 < C₀ R ∧ 0 < r₀ R) ∧
        ∀ r : Reaction → ℝ, (∀ R ∈ K, r R ∈ Ioo 0 (r₀ R)) →
          let P₁ := fun R => { P₀ R with r := r R }
          ∃ S : Reaction → Family, (∀ R ∈ K, Realizes (P₁ R) C (C₀ R) (S R)) ∧
            Boundary K P₁ S ∧ Criterion K P₁ S

/-! ## Reserved comparison signatures for the unproved solutions -/
theorem theorem_A : TheoremA := by sorry
theorem theorem_B : TheoremB := by sorry
theorem theorem_C : TheoremC := by sorry
theorem theorem_8_3 : Theorem8_3 := by sorry
theorem theorem_10_6 : Theorem10_6 := by sorry

end FoldManifolds
