import OMAStatements.S_arxiv_2112_14803
import Mathlib

open OMA.S_arxiv_2112_14803

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_14803.main := by
  intro F _ _ _ k _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x ⟨a, b, rfl⟩
    simp
  · intro t
    constructor
    · rintro ⟨a, b, h⟩
      have h0 : (![t ^ 3, t ^ 2, t, 1] : Fin 4 → F) 0 = (![0, b, k * b, a] : Fin 4 → F) 0 :=
        congrFun h 0
      simp only [Matrix.cons_val_zero] at h0
      by_contra ht
      exact pow_ne_zero 3 ht h0
    · rintro rfl
      refine ⟨1, 0, ?_⟩
      ext i
      fin_cases i <;> simp
  · rintro ⟨a, b, h⟩
    have h0 : (![1, 0, 0, 0] : Fin 4 → F) 0 = (![0, b, k * b, a] : Fin 4 → F) 0 :=
      congrFun h 0
    simp only [Matrix.cons_val_zero] at h0
    exact one_ne_zero h0
  · intro h
    have hx : (![0, 1, k * 1, 0] : Fin 4 → F) ∈ line k := ⟨0, 1, rfl⟩
    rw [h] at hx
    have h1 : (![0, 1, k * 1, 0] : Fin 4 → F) 1 = 0 := hx.2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    exact one_ne_zero h1
