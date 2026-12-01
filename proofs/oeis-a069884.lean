import OMAStatements.S_oeis_a069884
import Mathlib

open OMA.S_oeis_a069884

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a069884.main) := by
  rintro ⟨a, hspec, C, hbound⟩
  let n := C + 2
  have hn : 2 ≤ n := by omega
  have hleast := hspec n hn
  rcases hleast.1 with ⟨⟨h1, _, k, hk⟩, _⟩
  have hk2 : 2 ≤ k := by
    by_contra hklt
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [zero_pow (by omega)] at hk
      omega
    · rw [one_pow] at hk
      omega
  have hpow : 2 ^ n ≤ a n := by
    rw [hk]
    exact Nat.pow_le_pow_left hk2 n
  have hle : a n ≤ C := hbound n hn
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  omega
