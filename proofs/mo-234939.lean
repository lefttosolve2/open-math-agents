import OMAStatements.S_mo_234939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234939.main := by
  intro N
  refine ⟨(N.factorial : ℤ), by exact_mod_cast N.factorial_ne_zero, ?_⟩
  intro H hH hm
  by_contra hlt
  have hle : H.index ≤ N := not_lt.mp hlt
  have hpos : 0 < H.index := Nat.pos_of_ne_zero hH.index_ne_zero
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hpos hle
  have h1 : H.index • (1 : ℤ) ∈ H := H.nsmul_index_mem 1
  apply hm
  have h2 : (N.factorial : ℤ) = c • (H.index • (1 : ℤ)) := by
    rw [hc]
    push_cast
    simp [mul_comm]
  rw [h2]
  exact H.nsmul_mem h1 c
