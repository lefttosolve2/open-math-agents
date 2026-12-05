import OMAStatements.S_mo_265387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f h
  by_contra hf
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hf (LinearMap.ext hcon)
  have hb := h Set.univ
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).1 hb
  have h1 := hC (f (((|C| + 1) / f v) • v)) ⟨_, Set.mem_univ _, rfl⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, Real.norm_eq_abs] at h1
  have h2 : |C| + 1 ≤ abs (|C| + 1) := le_abs_self _
  have h3 : C ≤ |C| := le_abs_self C
  linarith
