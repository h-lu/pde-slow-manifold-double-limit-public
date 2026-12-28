module
public import Solution.Outgoing.Lift
public import Solution.Outgoing.Backward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The complete backward orbit at the terminal slow field
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
namespace BranchPlan
variable (h : BranchPlan d) {a b s t x x' : ℝ} {z z' : W} {n : ℕ} {v : X}

theorem right_lipschitz (n : ℕ) (hz : ‖z‖ < h.Z₀) :
    ∃ L, LipschitzOnWith L (fun a => d.speed n (par a (vOf (h.level n z) z)))
      (Icc (h.af n z) p.ρ) := by
  obtain ⟨M,hm,hM⟩ := d.velocity_jets
  have hb := (h.level_size n hz).le
  have ht := hz.trans_le h.zslow
  have ha (a) (ha : a ∈ Icc (h.af n z) p.ρ) : (par a z,h.level n z) ∈ speedDomain d.A d.V d.Z :=
    ⟨(h.right_inside hz ha).le,ht,hb⟩
  refine ⟨⟨M,hm⟩,LipschitzOnWith.of_dist_le_mul (fun a ha₁ a' ha₂ => ?_)⟩
  have hi := (hM n).diff (speedDomain_convex _ _ _) (ha a' ha₂) (ha a ha₁)
  rw [← d.velocity_eq _ (h.right_inside hz ha₁).le hb ht,
    ← d.velocity_eq _ (h.right_inside hz ha₂).le hb ht,dist_eq_norm,Real.dist_eq]
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,par_sub,sub_self,norm_zero,
    max_eq_left (abs_nonneg (a-a')),time_norm] using! hi

theorem orbit {c C : ℝ} (hc : 0 < c) (hz : ‖z‖ < h.Z₀) (hclip : clip n z = z)
    (hf : ∀ a ∈ Icc (h.af n z) p.ρ,
        d.speed n (par a (vOf (h.level n z) z)) ∈
          Icc (c*(a-h.af n z)^2) (C*(a-h.af n z)^2)) :
    ∃ u : ℝ → ℝ, u 0 = p.ρ ∧ Tendsto u atBot (𝓝 (h.af n z)) ∧ ∀ t ≤ 0,
      u t ∈ Ioc (h.af n z) p.ρ ∧
      HasDerivAt u (d.speed n (par (u t) (vOf (h.level n z) z))) t ∧
      Mild p n 0 t 0 (fun s => d.point n (par (u s) (vOf (h.level n z) z))) := by
  obtain ⟨_,hl⟩ := h.right_lipschitz n hz
  obtain ⟨u,hu,ht,hd⟩ := quadratic_escape (h.fold_lt n hz) hc hl hf
  exact ⟨u,hu,ht,fun t hs => ⟨(hd t hs).1,(hd t hs).2,
    d.lifted hs (h.level_size n hz).le (hz.trans_le h.zslow) hclip
      (fun s hs => (h.right_inside hz (Ioc_subset_Icc_self (hd s hs).1)).le)
      (fun s hs => (hd s hs).2)⟩⟩

theorem outgoing :
    ∃ c ∈ Ioc 0 h.floor, ∃ C ≥ h.ceiling, ∃ δ ∈ Ioc 0 h.Z₀,
      ∀ n red T w, let k := h.crit n red T
        P n (contact k w) = contact k w → ‖tail (contact k w)‖ < δ →
        height k (contact k w) = 0 → Outgoing p n (h.box c C) k w := by
  obtain ⟨c,hc,C,hC,δ,hδ,hh⟩ := h.right_speed
  refine ⟨c,hc,C,hC,δ,hδ,fun n red T w => ?_⟩
  let k := h.crit n red T
  let v := contact k w
  let z := tail v
  dsimp only
  intro hp hz he
  have hclip : clip n z = z := by
    change P n v = v at hp
    rw [show z = tail v from rfl,clip_tail,hp]
  have hv : vOf (h.level n z) z = v := by
    change v 0 - h.level n z = 0 at he
    rw [← sub_eq_zero.mp he]; exact vOf_decompose _
  have hf := hh n z hz
  have hu := h.orbit hc.1 (hz.trans_le hδ.2) hclip hf
  rw [hv] at hu hf
  exact ⟨hf,hu⟩

end BranchPlan

end FoldManifolds
