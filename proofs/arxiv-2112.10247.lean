import OMAStatements.S_arxiv_2112_10247
import Mathlib

namespace W207

open OMA.S_arxiv_2112_10247 Matrix

abbrev R2 := ℤ × ℤ

def h1 (x : R2) : Herm R2 := ⟨1, !![x], by
  refine Matrix.ext fun i j => ?_; fin_cases i; fin_cases j; simp [Matrix.conjTranspose_apply]⟩

def e0 : Herm R2 := ⟨0, 0, Subsingleton.elim _ _⟩

def U2 : Rect R2 (1+1) (1+1) := !![((0:ℤ),(1:ℤ)), ((1:ℤ),(0:ℤ)); ((1:ℤ),(0:ℤ)), ((0:ℤ),(1:ℤ))]

theorem key : HermEquivalent (hermSum (h1 ((1:ℤ),(0:ℤ))) (h1 ((0:ℤ),(1:ℤ))))
    (hermSum (h1 ((0:ℤ),(0:ℤ))) (h1 ((1:ℤ),(1:ℤ)))) := by
  refine ⟨rfl, U2, ⟨?_, ?_⟩, ?_⟩
  · decide
  · decide
  · decide


theorem equiv1 {x y : R2} (h : HermEquivalent (h1 x) (h1 y)) : x = y := by
  obtain ⟨hh, U, ⟨hU1, _⟩, hA⟩ := h
  change Rect R2 1 1 at U
  change !![x] = U * !![y] * Uᴴ at hA
  change U * Uᴴ = 1 at hU1
  have e1 := congrFun (congrFun hA (0 : Fin 1)) (0 : Fin 1)
  have e2 := congrFun (congrFun hU1 (0 : Fin 1)) (0 : Fin 1)
  simp [Matrix.mul_apply] at e1 e2
  rw [e1, mul_comm (U 0 0) y, mul_assoc, e2, mul_one]

theorem zero_equiv (A B : Herm R2) (hA : A.1 = 0) (hB : B.1 = 0) : HermEquivalent A B := by
  obtain ⟨n, M, hM⟩ := A
  obtain ⟨n', M', hM'⟩ := B
  simp only at hA hB
  subst hA hB
  exact ⟨rfl, 1, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩

theorem size_eq {A B : Herm R2} (h : HermEquivalent A B) : B.1 = A.1 := h.1

theorem not_free : ¬ FreeQuotient (@hermSum R2 _ _) (@HermEquivalent R2 _ _) := by
  classical
  rintro ⟨G, label, hs, hrel, hadd⟩
  have hl0 : label e0 = 0 := by
    have h1' : label (hermSum e0 e0) = label e0 := (hrel _ _).mpr (zero_equiv _ _ rfl rfl)
    rw [hadd] at h1'
    simpa using h1'
  have lab0 : ∀ A : Herm R2, label A = 0 ↔ A.1 = 0 := by
    intro A
    constructor
    · intro h
      rw [← hl0] at h
      have := size_eq ((hrel _ _).mp h)
      exact this.symm
    · intro h
      rw [← hl0]
      exact (hrel _ _).mpr (zero_equiv _ _ h rfl)
  have atom : ∀ x : R2, ∃ g, label (h1 x) = {g} := by
    intro x
    have hne : label (h1 x) ≠ 0 := by
      intro h
      have := (lab0 _).mp h
      simp [h1] at this
    obtain ⟨g, hg⟩ := Multiset.exists_mem_of_ne_zero hne
    have hc := Multiset.cons_erase hg
    by_cases hr : (label (h1 x)).erase g = 0
    · refine ⟨g, ?_⟩
      rw [← hc, hr]
      rfl
    · exfalso
      obtain ⟨B, hB⟩ := hs {g}
      obtain ⟨C, hC⟩ := hs ((label (h1 x)).erase g)
      have hBC : label (hermSum B C) = label (h1 x) := by
        rw [hadd, hB, hC, Multiset.singleton_add, hc]
      have hsz := size_eq ((hrel _ _).mp hBC.symm)
      have hB0 : B.1 ≠ 0 := fun h => by
        have := (lab0 B).mpr h
        rw [hB] at this
        simp at this
      have hC0 : C.1 ≠ 0 := fun h => by
        have := (lab0 C).mpr h
        rw [hC] at this
        exact hr this
      simp [hermSum, h1] at hsz
      omega
  obtain ⟨ga, ha⟩ := atom ((1:ℤ),(0:ℤ))
  obtain ⟨gb, hb⟩ := atom ((0:ℤ),(1:ℤ))
  obtain ⟨gc, hc⟩ := atom ((0:ℤ),(0:ℤ))
  obtain ⟨gd, hd⟩ := atom ((1:ℤ),(1:ℤ))
  have hk := (hrel _ _).mpr key
  rw [hadd, hadd, ha, hb, hc, hd] at hk
  have hmem : ga ∈ ({gc} : Multiset G) + {gd} := by
    rw [← hk]; simp
  simp at hmem
  rcases hmem with h | h
  · have := equiv1 ((hrel (h1 ((1:ℤ),(0:ℤ))) (h1 ((0:ℤ),(0:ℤ)))).mp (by rw [ha, hc, h]))
    simp at this
  · have := equiv1 ((hrel (h1 ((1:ℤ),(0:ℤ))) (h1 ((1:ℤ),(1:ℤ)))).mp (by rw [ha, hd, h]))
    simp at this

end W207

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2112_10247.main) := by
  intro h
  exact W207.not_free (h W207.R2).1

