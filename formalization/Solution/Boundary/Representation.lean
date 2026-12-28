module
public import Solution.Differentiation.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous extension of the moving-time boundary terms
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

def edgePart (p : Data) (e : ℝ) (j : ℕ) (σ : ℝ → Prop) (s : ℝ) (z : E) : Path := fun t =>
  pt (directed (fastGap p e j) (fun k => σ (fastGap p e j k)) (t-s) z.fst)
    (directed (slowGap p e j) (fun k => k ≠ j ∧ σ (slowGap p e j k)) (t-s) z.snd)

def edgeLift (p : Data) (e : ℝ) (j : ℕ) (B : Path) :=
  edgePart p e j (0 ≤ ·) (past p e) (B (past p e)) +
  edgePart p e j (· < 0) (last p e) (B (last p e))

theorem edgePart_fst (p : Data) (e : ℝ) (j : ℕ) (σ : ℝ → Prop) (s : ℝ) (z : E) (t : ℝ) (k : ℕ) :
    (edgePart p e j σ s z t).fst k =
      if σ (fastGap p e j k) then pulse |fastGap p e j k| s t * z.fst k else 0 :=
  directed_apply _ _ _ _ _

theorem edgePart_snd (p : Data) (e : ℝ) (j : ℕ) (σ : ℝ → Prop) (s : ℝ) (z : E) (t : ℝ) (k : ℕ) :
    (edgePart p e j σ s z t).snd k =
      if k ≠ j ∧ σ (slowGap p e j k) then pulse |slowGap p e j k| s t * z.snd k else 0 :=
  by
    rw [edgePart,pt_snd,directed_apply]
    split <;> simp_all [pulse]

theorem edge_split {l r : ℝ} (ht : t ∈ Icc l r) (d : ℝ) (b : ℝ → ℝ) :
    (if 0 ≤ d then pulse |d| l t*b l else 0) + (if d < 0 then pulse |d| r t*b r else 0) =
      Real.exp (-d*(t-edge l r d))*b (edge l r d) := by
  by_cases hd : 0 ≤ d
  · simp [edge,pulse,hd,not_lt.mpr hd,abs_of_nonneg hd,abs_of_nonneg (sub_nonneg.mpr ht.1)]
  have hn := lt_of_not_ge hd
  simp only [edge,ite_eq_right hd,ite_eq_left hn,zero_add,pulse,abs_of_neg hn,
    abs_of_nonpos (sub_nonpos.mpr ht.2),neg_neg,neg_mul,mul_neg]

theorem edgeLift_fst (ht : t ∈ stepInterval p e) (j k : ℕ) (B : Path) :
    (edgeLift p e j B t).fst k =
      Real.exp (-(fastGap p e j k)*(t-edgeFast p e j k))*(B (edgeFast p e j k)).fst k := by
  rw [edgeLift,Pi.add_apply,WithLp.add_fst,lp.coeFn_add,Pi.add_apply,edgePart_fst,edgePart_fst]
  exact edge_split ht _ (fun r => (B r).fst k)

theorem edgeLift_snd (ht : t ∈ stepInterval p e) (j k : ℕ) (B : Path) :
    (edgeLift p e j B t).snd k =
      if k = j then 0 else
        Real.exp (-(slowGap p e j k)*(t-edgeSlow p e j k))*(B (edgeSlow p e j k)).snd k := by
  rw [edgeLift,Pi.add_apply,WithLp.add_snd,lp.coeFn_add,Pi.add_apply,edgePart_snd,edgePart_snd]
  by_cases hk : k = j
  · simp [hk]
  simp only [hk,ne_eq,not_false_eq_true,true_and,↓reduceIte]
  exact edge_split ht _ (fun r => (B r).snd k)

theorem EdgeMatch.inverse (hb : EdgeMatch p e j V B) (hτ : τ ∈ stepInterval p e)
    (hc : Continuous G) (hr : (V τ).snd j = a) (hh : ShiftHeat p e j V G) :
    EqOn (V - edgeLift p e j B) (mixedInverse p e τ j a G) (stepInterval p e) := by
  have hl := hτ.1.trans hτ.2
  intro t ht
  apply pt_ext <;> refine eq_of_coords fun k => ?_
  · rw [Pi.sub_apply,WithLp.sub_fst,lp.coeFn_sub,Pi.sub_apply,edgeLift_fst ht,mixedInverse,
      linearMixed_fast _ _ _ _ _ ht hc]
    have he := (hh k).1.between ((fastRow k).continuous.comp hc).continuousOn
      (show edgeFast p e j k ∈ stepInterval p e from edge_mem hl _) ht
    rw [he,(hb k).1]
    unfold edgeFast response
    ring
  · rw [Pi.sub_apply,WithLp.sub_snd,lp.coeFn_sub,Pi.sub_apply,edgeLift_snd ht,mixedInverse,
      linearMixed_slow _ _ _ _ _ ht hc]
    have hs := (slowRow k).continuous.comp hc
    by_cases hk : k = j
    · subst k
      rw [ite_eq_left rfl,ite_eq_left rfl,sub_zero]
      have h₀ := (hh j).2
      rw [slowGap,sub_self] at h₀
      exact (response_iff_heat hτ hs.continuousOn _).mpr ⟨hr,h₀⟩ _ ht
    rw [ite_eq_right hk,ite_eq_right hk]
    have he := (hh k).2.between hs.continuousOn
      (show edgeSlow p e j k ∈ stepInterval p e from edge_mem hl _) ht
    rw [he,(hb k).2 hk]
    unfold edgeSlow response
    ring

def jetEdge (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (x u : D) (j : ℕ) :=
  edgeLift p e j (edgeInput p n e f x u j)

def jetRemainder (p : Data) (n : ℕ) (e i : ℝ) (f : Frame) (F : ℕ → D → Path) (x u : D) (j : ℕ) : Path :=
  obs p i ∘ (jetDiff p n e f F x u j - jetEdge p n e f x u j)

theorem PrefixJets.inverse (hq : PrefixJets p n e f F) (hx : x ∈ wideSet p e)
    (hj : J p e ≤ j ∧ keeps n j) (hi : i ≤ p.h) (u : D) :
    ∃ G, Continuous G ∧ EqOn (jetRemainder p n e i f F x u j)
        (mixedInverse p e x.fst j ((q p j)^((i-p.h)/2)*activeHigh p n e u j) G) (stepInterval p e) ∧
      ∀ t ∈ stepInterval p e, G t = obs p i (jetForce p n e f F x u j t) := by
  obtain ⟨G,hG,he,hh⟩ := hq.heat hx j u
  have ht := (hq.edge_data hx hj u).inverse (wide_step hx) hG (hq.row hx hj u) hh
  refine ⟨_,(obs_continuous hi).comp hG,fun t ht' => ?_,fun t ht' => congrArg (obs p i) (he ht')⟩
  unfold jetRemainder jetEdge
  rw [Function.comp_apply,ht ht',mixedInverse,obs_linearMixed hi ht' hG]
  rfl

end FoldManifolds
