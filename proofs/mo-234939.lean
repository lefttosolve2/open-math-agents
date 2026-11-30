import OMAStatements.S_mo_234939
import Mathlib.GroupTheory.OrderOfElement

-- m = N!: a subgroup of index k contains k = k • 1, and k ∣ N! when 1 ≤ k ≤ N.

theorem OMA.solution : type_of% @OMA.S_mo_234939.main := by
  intro N
  refine ⟨(N.factorial : ℤ), by exact_mod_cast (Nat.factorial_pos N).ne', fun H hH hm => ?_⟩
  by_contra hle
  push Not at hle
  have hk : H.index ≠ 0 := hH.index_ne_zero
  have hmem : ((H.index : ℕ) : ℤ) ∈ H := by
    have := AddSubgroup.nsmul_index_mem H (1 : ℤ)
    simpa using this
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hk) hle
  apply hm
  rw [hc, Nat.cast_mul]
  exact AddSubgroup.zsmul_mem H hmem (c : ℤ) |> fun h => by simpa [mul_comm] using h
