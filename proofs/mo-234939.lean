import OMAStatements.S_mo_234939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234939.main := by
  intro N
  refine ⟨(N.factorial : ℤ), by exact_mod_cast (Nat.factorial_pos N).ne', ?_⟩
  intro H hH hm
  by_contra hle
  rw [not_lt] at hle
  apply hm
  have hpos : 0 < H.index := Nat.pos_of_ne_zero hH.index_ne_zero
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hpos hle
  have h1 : (H.index : ℤ) ∈ H := by
    have := AddSubgroup.nsmul_index_mem H (1 : ℤ)
    simpa using this
  rw [show (N.factorial : ℤ) = (c : ℤ) * (H.index : ℤ) by rw [hc]; push_cast; ring]
  simpa using H.zsmul_mem h1 c

