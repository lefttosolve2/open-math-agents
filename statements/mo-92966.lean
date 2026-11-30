import Mathlib

/-!
# A bounded search for connected lattice fundamental domains

https://mathoverflow.net/questions/92966

The bounded enumeration in the answer rests on translating every connected
fundamental domain into the word ball of radius ⌊(l + 1) / 2⌋, where l is the
index. The standard coordinate edges define the word metric on ℤⁿ.
-/

namespace OMA.S_mo_92966

def grid (n : ℕ) : SimpleGraph (Fin n → ℤ) where
  Adj x y := ∃ i : Fin n, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1
  symm := by
    constructor
    rintro x y ⟨i, h⟩
    exact ⟨i, h.symm⟩
  loopless := by
    constructor
    rintro x ⟨i, h | h⟩ <;> have hi := congrFun h i <;>
      simp only [Pi.add_apply, Pi.single_eq_same] at hi <;> omega

theorem main :
    ∀ (n : ℕ) (L : AddSubgroup (Fin n → ℤ)) (D : Finset (Fin n → ℤ)),
      Function.Bijective (fun x : (D : Set (Fin n → ℤ)) =>
        (QuotientAddGroup.mk x.val : (Fin n → ℤ) ⧸ L)) →
      ((grid n).induce (D : Set (Fin n → ℤ))).Connected →
      ∃ c ∈ D, ∀ x ∈ D, ∃ p : (grid n).Walk 0 (x - c),
        p.length ≤ (L.index + 1) / 2 := by
  sorry

end OMA.S_mo_92966
