import OMAStatements.S_mo_238997
import Mathlib

/-! Proof. (1) Writing `u = x + h`, `v = y + h` and `k = g u - f x`, the two conditions say the
same thing: `f y + k = g v` iff `f y - f x = g v - g u`, and `v - u = y - x`.
(2) If `f y - f x = g v - g u` with `y - x = v - u = L`, then `φ t = f (x + t) - g (u + t)`
satisfies `φ 0 = φ L`, so by Rolle `φ' t = 0` for some `t ∈ (0, L)`, i.e.
`f' (x + t) = g' (u + t)` with `x + t ∈ (a, b)` and `u + t ∈ (c, d)`, contradicting the
disjointness of the derivative images. -/

open OMA.S_mo_238997 Set in
theorem OMA.solution : type_of% @OMA.S_mo_238997.main := by
  intro f g a b c d
  have part1 : uniqueInter f g (Icc a b) (Icc c d) ↔
      ∀ x y u v : ℝ, x ∈ Icc a b → y ∈ Icc a b → u ∈ Icc c d → v ∈ Icc c d →
        x < y → y - x = v - u → f y - f x ≠ g v - g u := by
    constructor
    · intro hU x y u v hx hy hu hv hxy hL heq
      have e1 : x + (u - x) = u := by ring
      have e2 : y + (u - x) = v := by linarith
      have := hU (u - x) (g u - f x) x y hxy hx hy (by rw [e1]; exact hu) (by rw [e2]; exact hv)
        (by rw [e1]; ring)
      apply this
      rw [e2]
      linarith
    · intro hR h k x y hxy hx hy hxh hyh hk hne
      exact hR x y (x + h) (y + h) hx hy hxh hyh hxy (by ring) (by linarith)
  refine ⟨part1, ?_⟩
  intro hfc hgc hfd hgd hdisj
  rw [part1]
  intro x y u v hx hy hu hv hxy hL heq
  have hc1 : ContinuousOn (fun t => f (x + t)) (Icc 0 (y - x)) :=
    hfc.comp (continuous_const.add continuous_id).continuousOn
      (fun t ht => ⟨by linarith [hx.1, ht.1], by linarith [hy.2, ht.2]⟩)
  have hc2 : ContinuousOn (fun t => g (u + t)) (Icc 0 (y - x)) :=
    hgc.comp (continuous_const.add continuous_id).continuousOn
      (fun t ht => ⟨by linarith [hu.1, ht.1], by linarith [hv.2, ht.2]⟩)
  have hφ : (fun t => f (x + t) - g (u + t)) 0 = (fun t => f (x + t) - g (u + t)) (y - x) := by
    have e1 : x + (y - x) = y := by ring
    have e2 : u + (y - x) = v := by linarith
    show f (x + 0) - g (u + 0) = f (x + (y - x)) - g (u + (y - x))
    rw [add_zero, add_zero, e1, e2]
    linarith
  obtain ⟨t, ht, hdt⟩ := exists_deriv_eq_zero (by linarith : (0 : ℝ) < y - x) (hc1.sub hc2) hφ
  have hxt : x + t ∈ Ioo a b := ⟨by linarith [hx.1, ht.1], by linarith [hy.2, ht.2]⟩
  have hut : u + t ∈ Ioo c d := ⟨by linarith [hu.1, ht.1], by linarith [hv.2, ht.2]⟩
  have hfa : DifferentiableAt ℝ f (x + t) := (hfd _ hxt).differentiableAt (Ioo_mem_nhds hxt.1 hxt.2)
  have hga : DifferentiableAt ℝ g (u + t) := (hgd _ hut).differentiableAt (Ioo_mem_nhds hut.1 hut.2)
  have h1 : HasDerivAt (fun s => f (x + s)) (deriv f (x + t)) t :=
    HasDerivAt.comp_const_add x t hfa.hasDerivAt
  have h2 : HasDerivAt (fun s => g (u + s)) (deriv g (u + t)) t :=
    HasDerivAt.comp_const_add u t hga.hasDerivAt
  rw [(h1.sub h2).deriv, sub_eq_zero] at hdt
  exact Set.disjoint_left.mp hdisj ⟨x + t, hxt, rfl⟩ ⟨u + t, hut, hdt.symm⟩
