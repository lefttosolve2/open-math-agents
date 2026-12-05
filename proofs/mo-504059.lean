import OMAStatements.S_mo_504059
import Mathlib

-- Counterexample: a unit segment [0,1] together with an isolated vertex 3.
-- The Ehrhart polynomial is t + 2, and -(p(-1)) = -1 < 0.

def OMA.cexP : OMA.S_mo_504059.LatticeComplex where
  cells := {(0, 0), (1, 1), (0, 1), (3, 3)}
  ordered := by decide
  endpoints := by decide
  commonFace := by decide
  oneDimensional := ⟨(0, 1), by decide, by decide⟩

lemma OMA.cex_points (t : ℤ) (ht : 0 < t) :
    OMA.S_mo_504059.latticePoints OMA.cexP t = insert (3 * t) (Finset.Icc 0 t) := by
  ext x
  simp only [OMA.S_mo_504059.latticePoints, OMA.cexP, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_Icc]
  constructor
  · rintro ⟨c, hc, h1, h2⟩
    rcases hc with rfl | rfl | rfl | rfl <;> simp only at h1 h2 <;> omega
  · rintro (h | ⟨h1, h2⟩)
    · exact ⟨(3, 3), by simp, by simp only; omega, by simp only; omega⟩
    · exact ⟨(0, 1), by simp, by simp only; omega, by simp only; omega⟩

lemma OMA.cex_card (t : ℤ) (ht : 0 < t) :
    ((OMA.S_mo_504059.latticePoints OMA.cexP t).card : ℤ) = t + 2 := by
  have hnot : 3 * t ∉ Finset.Icc (0 : ℤ) t := by
    simp only [Finset.mem_Icc, not_and, not_le]
    intro _
    omega
  rw [OMA.cex_points t ht, Finset.card_insert_of_notMem hnot, Int.card_Icc]
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504059.main) := by
  intro h
  have h1 := h OMA.cexP (Polynomial.X + Polynomial.C 2) (by
    intro t ht
    rw [OMA.cex_card t ht]
    simp) 1 (by norm_num)
  simp at h1
