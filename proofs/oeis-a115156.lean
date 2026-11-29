import OMAStatements.S_oeis_a115156

-- Statement: @Dugongue. Proof: Hermes, following the fast-solve scout's binary shift argument.
namespace OMA.S_oeis_a115156

private theorem ones (n : ℕ) : s2 (2^n - 1) = n := by
  induction n with
  | zero => simp [s2]
  | succ n ih =>
    have hp : 0 < 2^n := by positivity
    rw [pow_succ, show 2^n * 2 - 1 = 1 + 2*(2^n-1) by omega]
    unfold s2 at *
    rw [Nat.digits_add 2 (by decide) 1 (2^n-1) (by decide) (Or.inl (by decide))]
    simp [ih]

private theorem shift (u k : ℕ) (hu : 0 < u) : s2 (2^k*u) = s2 u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 2^k*u ≠ 0 := by positivity
    have hd := Nat.digits_add 2 (by decide) 0 (2^k*u) (by decide) (Or.inr hp)
    simp only [Nat.zero_add] at hd
    rw [pow_succ', Nat.mul_assoc]
    simpa [s2, hd] using ih

private theorem prodBound (l : List ℕ) (h : ∀ x ∈ l, 2 ≤ x) : 2^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

end OMA.S_oeis_a115156

open OMA.S_oeis_a115156 ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_oeis_a115156.main := by
  intro n hn
  let u := 2^n - 1
  have hpow : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) (by omega)
  have hu : 0 < u := by dsimp [u]; omega
  have hb := prodBound u.primeFactorsList (fun _ hx => (Nat.prime_of_mem_primeFactorsList hx).two_le)
  rw [Nat.prod_primeFactorsList hu.ne', ← cardFactors_apply] at hb
  have hk : cardFactors u ≤ n := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h.le
    have hlt : u < 2^n := by dsimp [u]; omega
    omega
  refine ⟨2^(n-cardFactors u)*u, (shift _ _ hu).trans (ones n), ?_⟩
  rw [cardFactors_mul (by positivity) hu.ne', cardFactors_apply_prime_pow Nat.prime_two]
  omega
