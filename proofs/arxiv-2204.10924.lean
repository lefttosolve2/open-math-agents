import OMAStatements.S_arxiv_2204_10924
import Mathlib

open scoped nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_10924.main := by
  intro R A _ _ _ _ _ I
  constructor
  · intro hI
    have hI' : IsUnit (I : Submodule R A) := hI.map (FractionalIdeal.coeSubmoduleHom R⁰ A)
    have hker : hI'.unit ∈ (Submodule.unitsToPic R A).ker := by
      rw [MonoidHom.mem_ker]; exact Subsingleton.elim _ _
    rw [Submodule.ker_unitsToPic] at hker
    obtain ⟨a, ha⟩ := hker
    refine ⟨a, FractionalIdeal.coeToSubmodule_injective ?_⟩
    have h2 := congrArg Units.val ha
    change (I : Submodule R A) = (FractionalIdeal.spanSingleton R⁰ (a : A) : Submodule R A)
    rw [FractionalIdeal.coe_spanSingleton]
    simpa using h2.symm
  · rintro ⟨a, rfl⟩
    refine IsUnit.of_mul_eq_one (FractionalIdeal.spanSingleton R⁰ (↑a⁻¹ : A)) ?_
    rw [FractionalIdeal.spanSingleton_mul_spanSingleton, Units.mul_inv,
      FractionalIdeal.spanSingleton_one]
