import OMAStatements.S_mse_1971626

/-!
# mse-1971626: a totient value taken only once comes from a multiple of `4`

If `n` is odd, then `φ(2n) = φ(2) φ(n) = φ(n)` with `2n ≠ n`. If `n = 2m` with `m` odd, then
`φ(m) = φ(2m) = φ(n)` with `m ≠ n`. Either way `n` is not the only solution, so `4 ∣ n`.
-/

-- Problem: Math.SE 1971626 (Carmichael's totient observation)
-- Credit: @SulkBash

theorem OMA.solution : type_of% @OMA.S_mse_1971626.main := by
  intro n hn hu
  by_contra h4
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
  · have hmodd : Odd m := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | h
      · exact absurd ⟨k, by omega⟩ h4
      · exact h
    have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hmodd
    have ht : m.totient = n.totient := by
      rw [hm, ← two_mul, Nat.totient_mul hcop, Nat.totient_two, one_mul]
    have := hu m ht
    omega
  · have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
    have ht : (2 * n).totient = n.totient := by
      rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
    have := hu (2 * n) ht
    omega
