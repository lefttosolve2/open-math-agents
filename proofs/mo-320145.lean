import OMAStatements.S_mo_320145
import Mathlib

/-!
# MO 320145, case `n = 2`: the least `d` is `1`

`P = X²` takes the values `1, 0, 1` at `-1, 0, 1`, so `d = 1` works. For `d = 0` the three points
would be roots of `P`, but a polynomial of degree `2` has at most two roots.
-/

namespace OMA.P320145

open Polynomial

theorem main' : IsLeast {d : ℕ | ∃ P : Polynomial ℤ, P.natDegree = 2 ∧
    ∃ S : Finset ℤ, S.card = 3 ∧ ∀ x ∈ S, 0 ≤ P.eval x ∧ P.eval x ≤ (d : ℤ)} 1 := by
  refine ⟨⟨X ^ 2, by simp, {-1, 0, 1}, by decide, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  · rintro d ⟨P, hP, S, hS, h⟩
    by_contra hd
    have hd0 : d = 0 := by omega
    subst hd0
    have hP0 : P ≠ 0 := by rintro rfl; simp at hP
    have hsub : S ⊆ P.roots.toFinset := fun x hx => by
      have hx' := h x hx
      rw [Nat.cast_zero] at hx'
      rw [Multiset.mem_toFinset, mem_roots hP0]
      exact le_antisymm hx'.2 hx'.1
    have h1 := Finset.card_le_card hsub
    have h2 := Multiset.toFinset_card_le P.roots
    have h3 := card_roots' P
    omega

end OMA.P320145

theorem OMA.solution : type_of% @OMA.S_mo_320145.main := OMA.P320145.main'
