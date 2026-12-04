import OMAStatements.S_mo_504059
import Mathlib

namespace OMA.X_mo_504059
open OMA.S_mo_504059

def cx : LatticeComplex where
  cells := {(0, 1), (0, 0), (1, 1), (3, 3)}
  ordered := by decide
  endpoints := by decide
  commonFace := by decide
  oneDimensional := ⟨(0, 1), by decide, by decide⟩

theorem pts (t : ℤ) (ht : 0 < t) : latticePoints cx t = insert (3 * t) (Finset.Icc 0 t) := by
  ext x
  simp only [latticePoints, cx, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_Icc]
  constructor
  · rintro ⟨c, hc, h1, h2⟩
    rcases hc with rfl | rfl | rfl | rfl <;> simp at h1 h2 <;> omega
  · rintro (h | ⟨h1, h2⟩)
    · exact ⟨(3, 3), by simp, by simp; omega, by simp; omega⟩
    · exact ⟨(0, 1), by simp, by simp; omega, by simp; omega⟩

theorem card_pts (t : ℤ) (ht : 0 < t) : ((latticePoints cx t).card : ℤ) = t + 2 := by
  rw [pts t ht, Finset.card_insert_of_notMem (by simp; omega), Int.card_Icc]
  push_cast
  omega

end OMA.X_mo_504059

open OMA.X_mo_504059 OMA.S_mo_504059 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504059.main) := by
  intro h
  have := h cx (Polynomial.X + Polynomial.C 2) (fun t ht => by
    rw [card_pts t ht]; simp) 1 one_pos
  simp at this
