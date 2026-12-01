import OMAStatements.S_mo_206959
import Mathlib

/-!
Injectivity. Suppose `(p, π)` and `(p', π')` give the same matrix. The diagonals give
`d(π i) = d'(π' i)` with `d, d'` strictly increasing on the grid, so `σ = π' ∘ π⁻¹` satisfies
`d = d' ∘ σ` and is strictly increasing, hence the identity: `π = π'`. Then `p` and `p'` agree on
the `n × n` grid; both have degree `< n` in each variable and the grid points are distinct, so
by uniqueness of interpolation (first in `x`, then each coefficient in `y`) `p = p'`.
-/

open OMA.S_mo_206959
open Polynomial

namespace PF12_mo_206959

theorem grid_inj (n : ℕ) (hn : 0 < n) : Function.Injective (grid : Fin n → ℝ) := by
  intro i j h
  unfold grid at h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_left_inj' hn'] at h
  exact Fin.ext (by exact_mod_cast (add_right_cancel h))

theorem deg_lt {q : ℝ[X]} {n : ℕ} (hn : 0 < n) (h : q.natDegree < n) : q.degree < n := by
  by_cases hq : q = 0
  · rw [hq, degree_zero]; exact WithBot.bot_lt_coe _
  · rw [degree_eq_natDegree hq]; exact_mod_cast h

end PF12_mo_206959

open PF12_mo_206959

theorem OMA.solution : type_of% @OMA.S_mo_206959.main := by
  intro n hn ⟨⟨p, hp⟩, π⟩ ⟨⟨p', hp'⟩, π'⟩ h
  simp only at h
  have hM : ∀ i j, evaluate p (grid (π i)) (grid (π j)) = evaluate p' (grid (π' i)) (grid (π' j)) :=
    fun i j => congrFun (congrFun h i) j
  let d : Fin n → ℝ := fun a => evaluate p (grid a) (grid a)
  let d' : Fin n → ℝ := fun a => evaluate p' (grid a) (grid a)
  have hd : StrictMono d := hp.2.2.1
  have hd' : StrictMono d' := hp'.2.2.1
  let σ : Fin n ≃ Fin n := π.symm.trans π'
  have hσ : ∀ a, d a = d' (σ a) := by
    intro a
    have := hM (π.symm a) (π.symm a)
    simp only [Equiv.apply_symm_apply] at this
    exact this
  have hσm : StrictMono σ := by
    intro a b hab
    have := hd hab
    rw [hσ, hσ] at this
    exact hd'.lt_iff_lt.1 this
  have hσ' : StrictMono σ.symm := by
    intro a b hab
    by_contra hc
    push_neg at hc
    rcases hc.lt_or_eq with hc | hc
    · have := hσm hc
      simp at this
      exact absurd hab (not_lt.2 this.le)
    · have := congrArg σ hc
      simp at this
      exact absurd hab (by rw [this]; exact lt_irrefl _)
  have hid : ∀ a, σ a = a := by
    intro a
    refine le_antisymm ?_ hσm.le_apply
    have := hσ'.le_apply (x := σ a)
    simpa using this
  have hππ : π = π' := by
    ext a
    have := hid (π a)
    simp [σ] at this
    exact congrArg Fin.val this.symm |>.symm ▸ rfl
  subst hππ
  have hgrid : ∀ a b : Fin n, evaluate p (grid a) (grid b) = evaluate p' (grid a) (grid b) := by
    intro a b
    have := hM (π.symm a) (π.symm b)
    simpa using this
  let s : Finset ℝ := Finset.univ.image (grid : Fin n → ℝ)
  have hs : s.card = n := by
    rw [Finset.card_image_of_injective _ (grid_inj n hn), Finset.card_univ, Fintype.card_fin]
  have hrow : ∀ b : Fin n, p.map (evalRingHom (grid b)) = p'.map (evalRingHom (grid b)) := by
    intro b
    refine eq_of_degrees_lt_of_eval_finset_eq s ?_ ?_ ?_
    · rw [hs]
      exact deg_lt hn ((natDegree_map_le).trans_lt hp.1)
    · rw [hs]
      exact deg_lt hn ((natDegree_map_le).trans_lt hp'.1)
    · intro x hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      exact hgrid a b
  have hcoeff : ∀ k, p.coeff k = p'.coeff k := by
    intro k
    refine eq_of_degrees_lt_of_eval_finset_eq s ?_ ?_ ?_
    · rw [hs]; exact deg_lt hn (hp.2.1 k)
    · rw [hs]; exact deg_lt hn (hp'.2.1 k)
    · intro y hy
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
      have := congrArg (fun q => q.coeff k) (hrow b)
      simpa [coeff_map] using this
  have : p = p' := Polynomial.ext hcoeff
  subst this
  rfl
