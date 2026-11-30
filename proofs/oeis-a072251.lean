import OMAStatements.S_oeis_a072251

-- Problem: OEIS A072251: (3*a(n)+1)/2^(2*n + 1) = 23-6*n.
-- Upstream: formal-conjectures statements/oeis-a072251.lean:0 (declaration OMA.S_oeis_a072251.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
`(23 - 6n) · 2^(2n+1) ≡ 2 · 2 ≡ 1 (mod 3)`, since `23 - 6n ≡ 2` and `2^(2n+1) = 2 · 4^n ≡ 2`.
So `3` divides `(23 - 6n) · 2^(2n+1) - 1`, and the integer division defining `a n` is exact.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a072251.main := by
  intro n
  unfold OMA.S_oeis_a072251.a
  have hpow : ∀ m : ℕ, (2:ℤ) ^ (2 * m + 1) % 3 = 2 := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, Int.mul_emod, ih]
      norm_num
  have hdvd : (3:ℤ) ∣ (23 - 6 * (n:ℤ)) * 2 ^ (2 * n + 1) - 1 := by
    have h1 : (23 - 6 * (n:ℤ)) % 3 = 2 := by omega
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, Int.mul_emod, h1, hpow n]
    norm_num
  rw [Int.mul_ediv_cancel' hdvd]
  ring
