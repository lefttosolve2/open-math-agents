import OMAStatements.S_mo_504059
import Mathlib

namespace OMA.P_mo_504059

open OMA.S_mo_504059 Polynomial

theorem disproof : ¬ (type_of% @OMA.S_mo_504059.main) := by
  intro hmain
  let P : LatticeComplex :=
    { cells := {(0, 1), (0, 0), (1, 1), (5, 5)}
      ordered := by decide
      endpoints := by decide
      commonFace := by decide
      oneDimensional := ⟨(0, 1), by decide, by decide⟩ }
  let p : Polynomial ℤ := X + C 2
  have heval : ∀ t : ℤ, 0 < t → p.eval t = ((latticePoints P t).card : ℤ) := by
    intro t ht
    have hset : latticePoints P t = Finset.Icc 0 t ∪ {5 * t} := by
      ext z
      simp only [latticePoints, P, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_union, Finset.mem_Icc]
      constructor
      · rintro ⟨c, hc, hz⟩
        rcases hc with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr (by linarith)
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨(0, 1), Or.inl rfl, by linarith, by linarith⟩
        · exact ⟨(5, 5), Or.inr (Or.inr (Or.inr rfl)), by dsimp only; linarith, by dsimp only; linarith⟩
    have hdisj : Disjoint (Finset.Icc 0 t) {5 * t} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
      omega
    rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Int.card_Icc]
    simp only [p, eval_add, eval_X, eval_C]
    omega
  have hneg := hmain P p heval 1 zero_lt_one
  simp only [p, eval_add, eval_X, eval_C] at hneg
  omega

end OMA.P_mo_504059

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504059.main) :=
  OMA.P_mo_504059.disproof
