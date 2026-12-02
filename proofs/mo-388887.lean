import OMAStatements.S_mo_388887
import Mathlib

open OMA.S_mo_388887 in
theorem OMA.solution : type_of% @OMA.S_mo_388887.main := by
  have key : ∀ f : F →+ F, Realized f → f = 0 := by
    rintro f ⟨B, _, i, q, hi, hq, hk, h⟩
    ext x
    obtain ⟨b, rfl⟩ := hq x
    have h2 : 2 • b ∈ q.ker := by
      rw [AddMonoidHom.mem_ker, map_nsmul]
      generalize q b = y; fin_cases y <;> decide
    rw [hk] at h2
    obtain ⟨a, ha⟩ := h2
    have h4 : (4:ℕ) • b = i (2 • a) := by
      rw [map_nsmul, ha, ← mul_nsmul]
    have : (2:ℕ) • a = 0 := by generalize a = y; fin_cases y <;> decide
    rw [this, map_zero] at h4
    apply hi
    rw [h b, h4]; simp
  refine ⟨key, fun h => ?_⟩
  have := key _ h
  have := congrArg (fun g => g 1) this
  simp at this
