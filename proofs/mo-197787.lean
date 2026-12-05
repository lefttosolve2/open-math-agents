import OMAStatements.S_mo_197787
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_197787.main) := by
  intro h
  haveI hs := h 3 4 (by norm_num) (by norm_num)
  have hmem : (Finsupp.single (-1 : ℤ) (1 : ℂ)) ∈
      OMA.S_mo_197787.boundaries (((4 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ)) :=
    (Submodule.Quotient.mk_eq_zero _).1 (Subsingleton.elim _ _)
  have hle : OMA.S_mo_197787.boundaries (((4 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ)) ≤
      LinearMap.ker (Finsupp.lapply (-1 : ℤ) : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ) := by
    unfold OMA.S_mo_197787.boundaries
    rw [Submodule.span_le]
    rintro x (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lapply_apply, Finsupp.single_apply,
        if_neg (by omega)]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lapply_apply, Finsupp.single_apply,
        if_neg (by push_cast; omega)]
  have h1 := hle hmem
  rw [LinearMap.mem_ker, Finsupp.lapply_apply, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1
