import OMAStatements.S_mo_219223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219223.main := by
  intro ε hε
  refine ⟨?_, ?_⟩
  · intro x hx i j hij
    exact lt_trans hε (hx i j hij)
  · intro hsub
    let x : Fin 2 → ℝ := ![0, ε / 2]
    have hx0 : x ∈ S_mo_219223.config 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · trivial
      · aesop
      · aesop
      · trivial
    have hxe : x ∈ S_mo_219223.config ε := hsub hx0
    have h := hxe 0 1 (by decide)
    dsimp [x] at h
    norm_num at h
    rw [abs_of_pos hε] at h
    linarith
