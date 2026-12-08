import OMAReductions.R_oeis_a069581_R1

/-! Parity of the number of odd greedy steps.

Write the current remainder as `N / D` with `D` odd. A step on a positive remainder subtracts
`1 / x` with `x` odd and `1 / x` at most the remainder, giving `(N x - D) / (D x)`: the
remainder stays nonnegative, the denominator stays odd, and the numerator changes parity.
Starting from `m / n`, after `j` steps `N + m + j` is even. When the remainder first reaches
`0` after `k` steps, the numerator is `0`, so `m + k` is even. -/

open OMA.S_oeis_a069581

namespace A069581ParityProof

/-- On a positive remainder the step subtracts `1 / x` for some odd `x` with `1 / x ≤ q`. -/
theorem step_spec (q : ℚ) (hq : 0 < q) :
    ∃ x : ℕ, Odd x ∧ (1 : ℚ) / (x : ℚ) ≤ q ∧ oddGreedyStep q = q - 1 / (x : ℚ) := by
  have hne : {d : ℕ | Odd d ∧ (1 : ℚ) / (d : ℚ) ≤ q}.Nonempty := by
    obtain ⟨d, hd⟩ := exists_nat_gt (1 / q)
    refine ⟨2 * d + 1, ?_⟩
    show Odd (2 * d + 1) ∧ (1 : ℚ) / ((2 * d + 1 : ℕ) : ℚ) ≤ q
    refine ⟨⟨d, rfl⟩, ?_⟩
    have hd' : 1 < (d : ℚ) * q := (div_lt_iff₀ hq).mp hd
    have hdq : 0 ≤ (d : ℚ) * q := mul_nonneg (Nat.cast_nonneg d) hq.le
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  obtain ⟨hodd, hle⟩ := Nat.sInf_mem hne
  refine ⟨_, hodd, hle, ?_⟩
  rw [oddGreedyStep]
  exact if_neg (not_le.mpr hq)

/-- After `j ≤ k` steps the remainder is a nonnegative fraction `N / D` with `D` odd and
`N + m + j` even. -/
theorem invariant (m n k : ℕ) (hn : Odd n)
    (hpos : ∀ j : ℕ, j < k → oddGreedyStep^[j] ((m : ℚ) / (n : ℚ)) ≠ 0) :
    ∀ j : ℕ, j ≤ k → ∃ N : ℤ, ∃ D : ℕ, Odd D ∧ 0 ≤ oddGreedyStep^[j] ((m : ℚ) / (n : ℚ)) ∧
      oddGreedyStep^[j] ((m : ℚ) / (n : ℚ)) = (N : ℚ) / (D : ℚ) ∧ Even (N + m + j) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨m, n, hn, ?_, ?_, ⟨m, by simp⟩⟩
    · rw [Function.iterate_zero_apply]
      positivity
    · simp [Function.iterate_zero_apply]
  | succ j ih =>
    intro hj
    obtain ⟨N, D, hD, hnn, hq, hpar⟩ := ih (by omega)
    have hqpos : 0 < oddGreedyStep^[j] ((m : ℚ) / (n : ℚ)) :=
      lt_of_le_of_ne hnn (Ne.symm (hpos j (by omega)))
    obtain ⟨x, hx, hxle, hstep⟩ := step_spec _ hqpos
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.pos.ne'
    have hx0 : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.pos.ne'
    refine ⟨N * x - D, D * x, Nat.odd_mul.mpr ⟨hD, hx⟩, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hstep]
      linarith
    · rw [Function.iterate_succ_apply', hstep, hq]
      push_cast
      rw [div_sub_div _ _ hD0 hx0]
      ring
    · obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hD
      obtain ⟨c, hc⟩ := hpar
      exact ⟨c + N * a - b, by push_cast; linear_combination hc⟩

end A069581ParityProof

/-- At the first `k` with remainder `0` the numerator vanishes, so `m + k` is even. -/
theorem OMA.solution : OMA.R_oeis_a069581_R1.H1 := by
  intro m n k hn _ _ hk hpos
  obtain ⟨N, D, hD, -, hq, hpar⟩ := A069581ParityProof.invariant m n k hn hpos k le_rfl
  rw [hk] at hq
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.pos.ne'
  have hN : N = 0 := by
    rcases div_eq_zero_iff.mp hq.symm with h | h
    · exact_mod_cast h
    · exact absurd h hD0
  rw [hN, zero_add] at hpar
  have hmk : Even (m + k) := by exact_mod_cast hpar
  rw [Nat.even_add] at hmk
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, hmk]
