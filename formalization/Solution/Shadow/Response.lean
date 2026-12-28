module
public import Solution.Shadow.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear responses for forward fast and mixed slow equations
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n i j : ℕ} {K b C M e t u T a h v α β R L H σ N ι τ d δ r s : ℝ}
  {x y z : E} {X₀ X₁ : X} {w : W} {m : Frame} {S : Family} {Y Z F G : Path}
  {ν : ℕ → ℝ} {f g : ℝ → X}

theorem green_diffusion (hT : 0 ≤ T) (hf : Continuous f) (ν : ℕ → ℝ) :
    Diffusion ν 0 T (green ν 0 T f) f := by
  refine ⟨hT,(green_continuous _ _ _ hf).continuousOn,hf.continuousOn,fun t ht j => ?_⟩
  have hc : ContinuousOn (fun s => f s j) (Icc 0 T) :=
    ((coeffCL j).continuous.comp hf).continuousOn
  have hi := edge_mem hT (ν j)
  have hb : green ν 0 T f (edge 0 T (ν j)) j = 0 := by
    rw [green_apply _ hi hf,response_initial]
  exact (heat_of_response hi hc (x := fun s => green ν 0 T f s j)
    (fun _ hs => by rw [hb]; exact green_apply _ hs hf _)).ode hc ht

def driven (ν : ℕ → ℝ) (T : ℝ) (x : X) (f : ℝ → X) : ℝ → X :=
  fun t => fieldHeat ν t x + green ν 0 T f t

theorem driven_cont (ν : ℕ → ℝ) (T : ℝ) (x : X) (hf : Continuous f) :
    Continuous (driven ν T x f) :=
  ((fieldHeat_continuous ν).comp (f := fun t => (t,x)) (by fun_prop)).add
    (green_continuous _ _ _ hf)

theorem driven_apply (hν : ∀ j, 0 ≤ ν j) (ht : t ∈ Icc 0 T) (x : X) (hf : Continuous f)
    (j : ℕ) :
    driven ν T x f t j = response (ν j) 0 (x j) (fun r => f r j) t := by
  rw [driven,lp.coeFn_add,Pi.add_apply,fieldHeat_apply hν ht.1,green_apply _ ht hf,
    edge,ite_eq_left (hν _),response,response,sub_zero,mul_zero,zero_add]

theorem driven_initial (hν : ∀ j, 0 ≤ ν j) (hT : 0 ≤ T) (x : X) (hf : Continuous f) :
    driven ν T x f 0 = x := by
  apply eq_of_coords
  intro j
  rw [driven_apply hν (left_mem_Icc.mpr hT) _ hf,response_initial]

theorem driven_diffusion (hν : ∀ j, 0 ≤ ν j) (hT : 0 ≤ T) (x : X) (hf : Continuous f) :
    Diffusion ν 0 T (driven ν T x f) f := by
  refine ⟨hT,(driven_cont _ _ _ hf).continuousOn,hf.continuousOn,fun t ht j => ?_⟩
  have hc : ContinuousOn (fun s => f s j) (Icc 0 T) :=
    ((coeffCL j).continuous.comp hf).continuousOn
  have hh : Heat (ν j) 0 T (fun s => driven ν T x f s j) (fun s => f s j) := by
    intro s hs
    dsimp only
    rw [driven_initial hν hT x hf]
    exact driven_apply hν hs x hf _
  exact hh.ode hc ht

theorem driven_bound (hd : 0 < d) (hν : ∀ j, d ≤ ν j)
    (hf : Continuous f) (hg : Continuous g)
    (hN : 0 ≤ N) (hh : ∀ s ∈ Icc 0 T, ‖f s-g s‖ ≤ N) (ht : t ∈ Icc 0 T) (x y : X) :
    ‖driven ν T x f t - driven ν T y g t‖ ≤ ‖x-y‖ + N/d := by
  have h₀ (j) := hd.le.trans (hν j)
  have hT := ht.1.trans ht.2
  have h := ((driven_diffusion h₀ hT x hf).sub
    (driven_diffusion h₀ hT y hg)).estimate hd hν hN hh ht
  rw [Pi.sub_apply,Pi.sub_apply,driven_initial h₀ hT x hf,driven_initial h₀ hT y hg] at h
  exact h.trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le)
      (sub_nonneg.mpr ht.1)))) le_rfl)

theorem green_bound (hd : 0 < d) (hν : ∀ j, d ≤ |ν j|)
    (hf : Continuous f) (hg : Continuous g)
    (hh : ∀ s ∈ Icc 0 T, ‖f s-g s‖ ≤ N) (ht : t ∈ Icc 0 T) :
    ‖green ν 0 T f t - green ν 0 T g t‖ ≤ 2*(N/d) := by
  have hi := green_gap (R := fun _ => True) hd (fun j _ => hν j) ht (hf.sub hg) hh
  rw [green_sub _ _ _ hf hg,← show selectRows (fun _ => True) (green ν 0 T (f-g) t) =
    green ν 0 T (f-g) t from eq_of_coords fun _ => by simp [selectRows_apply]]
  exact hi

end FoldManifolds
