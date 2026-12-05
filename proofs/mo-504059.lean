import OMAStatements.S_mo_504059
import Mathlib
open OMA.S_mo_504059
namespace OMAAux_S_mo_504059

theorem main_aux : ¬ (∀ (P : LatticeComplex) (p : Polynomial ℤ),
      (∀ t : ℤ, 0 < t → p.eval t = ((latticePoints P t).card : ℤ)) →
      ∀ t : ℤ, 0 < t → 0 ≤ -(p.eval (-t))) := by
  intro h
  obtain ⟨P, hP⟩ : ∃ P : LatticeComplex, P.cells = {(0,1), (0,0), (1,1), (5,5)} :=
    ⟨⟨{(0,1), (0,0), (1,1), (5,5)}, by decide, by decide, by decide, ⟨(0,1), by decide, by decide⟩⟩, rfl⟩
  have hcount : ∀ t : ℤ, 0 < t → (Polynomial.X + 2 : Polynomial ℤ).eval t = ((latticePoints P t).card : ℤ) := by
    intro t ht
    have hset : latticePoints P t = insert (5*t) (Finset.Icc 0 t) := by
      unfold latticePoints
      rw [hP]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left, Finset.mem_Icc]
      constructor
      · rintro (h1 | h1 | h1 | h1) <;> omega
      · rintro (h1 | h1)
        · right; right; right; omega
        · left; omega
    rw [hset, Finset.card_insert_of_notMem (by rw [Finset.mem_Icc]; omega), Int.card_Icc,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have := h P (Polynomial.X + 2) hcount 1 one_pos
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat] at this
  omega
end OMAAux_S_mo_504059

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504059.main) := by exact @OMAAux_S_mo_504059.main_aux
