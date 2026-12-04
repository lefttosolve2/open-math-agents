import OMAStatements.S_mo_439793
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439793.main := by
  rintro ⟨A, hA⟩
  have hne : ∀ i, A.col i ≠ 0 := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, i ≠ j := ⟨i + 1, by decide +revert⟩
    have h := (hA i j hj).ne_zero 0
    simpa using h
  have hinj : Function.Injective A.col := by
    intro i j hij
    by_contra h
    have h2 := (hA i j h).injective
    have h01 : (0 : Fin 2) = 1 := h2 (by simp [hij])
    exact absurd h01 (by decide)
  have hf : Function.Injective
      (fun i => (⟨A.col i, hne i⟩ : {v : Fin 2 → ZMod 2 // v ≠ 0})) :=
    fun i j h => hinj (by simpa using h)
  have hle := Fintype.card_le_of_injective _ hf
  have hc : Fintype.card {v : Fin 2 → ZMod 2 // v ≠ 0} = 3 := by decide
  rw [hc, Fintype.card_fin] at hle
  omega
