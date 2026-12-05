import OMAStatements.S_mo_504059
import Mathlib

-- Proof against a statement another account has sent (pull request 151122); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504059.main)`.

def P0 : OMA.S_mo_504059.LatticeComplex where
  cells := {(0,0),(1,1),(0,1),(3,3),(5,5)}
  ordered := by decide
  endpoints := by decide
  commonFace := by decide
  oneDimensional := by decide

theorem lp_eq (t : ℤ) (ht : 0 < t) : OMA.S_mo_504059.latticePoints P0 t = insert (3*t) (insert (5*t) (Finset.Icc 0 t)) := by
  ext x
  simp only [OMA.S_mo_504059.latticePoints, P0, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
  constructor
  · rintro ⟨c, hc, h1, h2⟩
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp at h1 h2 <;> omega
  · intro h
    rcases h with h | h | h
    · exact ⟨(3,3), by simp, by simp; omega, by simp; omega⟩
    · exact ⟨(5,5), by simp, by simp; omega, by simp; omega⟩
    · exact ⟨(0,1), by simp, by simp; omega, by simp; omega⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504059.main) := by
  intro h
  have key : ∀ t : ℤ, 0 < t → (Polynomial.X + Polynomial.C 3 : Polynomial ℤ).eval t = ((OMA.S_mo_504059.latticePoints P0 t).card : ℤ) := by
    intro t ht
    rw [lp_eq t ht, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Int.card_Icc]
    · simp; omega
    · simp; omega
    · simp; omega
  have := h P0 _ key 1 one_pos
  norm_num at this
