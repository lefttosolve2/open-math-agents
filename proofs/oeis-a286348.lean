import OMAStatements.S_oeis_a286348
import Mathlib

-- The absolute value of the smaller base is exactly one less than the larger.
private lemma sandwich (a b : ℤ) (h : a + b = 1) (n : ℕ) :
    max a b ^ n ≤ a ^ (n+1) + b ^ (n+1) ∧
    a ^ (n+1) + b ^ (n+1) ≤ max a b ^ (n+2) := by
  wlog hab : b ≤ a generalizing a b
  · rw [max_comm, add_comm]
    exact this b a (by omega) (by omega)
  rw [max_eq_left hab]
  have ha : 1 ≤ a := by omega
  have hb : |b| = a - 1 := by rw [abs_of_nonpos (by omega)]; omega
  have e : |b ^ (n+1)| ≤ a ^ n * (a-1) := by
    rw [abs_pow, hb, pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by omega) (by omega) _) (by omega)
  rw [abs_le] at e
  rw [pow_succ a (n+1), pow_succ a n]
  constructor
  · linarith [e.1]
  · nlinarith only [e.2, mul_nonneg (pow_nonneg (by omega : 0 ≤ a) n) (sq_nonneg (a-1))]

theorem OMA.solution : type_of% @OMA.S_oeis_a286348.main := by
  intro y x hx hp
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd x with ⟨k, rfl⟩ | ⟨p, hprime, ⟨u, rfl⟩, ho⟩
  · cases k with
    | zero => norm_num at hp
    | succ k => exact Or.inr (Or.inl ⟨k+1, by omega, rfl⟩)
  rcases u with _ | u
  · exact Or.inl (mul_zero _)
  by_cases hu : u = 0
  · subst u
    rw [zero_add, mul_one]
    exact Or.inr (Or.inr ⟨hprime, ho⟩)
  have h3 : 3 ≤ p := by
    have := hprime.two_le
    obtain ⟨t, ht⟩ := ho
    omega
  let a := 1+y
  let b := -y
  have hab : a + b = 1 := by unfold a b; ring
  obtain ⟨v, hv⟩ : ∃ v, p*(u+1) = v+1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero hprime.ne_zero (Nat.succ_ne_zero u))
  rw [hv] at hx hp
  have upper := sandwich a b hab v
  have large : 1 < max a b := by
    have ht : 1 < a^(v+1)+b^(v+1) := by
      have := hp.one_lt
      change 1 < ((1+y)^(v+1)+(-y)^(v+1))
      omega
    by_contra! h
    have e : max a b = 1 := by omega
    simp only [e, one_pow] at upper
    omega
  have gap : u + 2 < v := by nlinarith [Nat.pos_of_ne_zero hu]
  have lower := sandwich a b hab u
  have h1 := lt_of_lt_of_le (one_lt_pow₀ large hu) lower.1
  have h2 := lower.2.trans_lt ((pow_lt_pow_right₀ large gap).trans_le upper.1)
  have hd : a^(u+1)+b^(u+1) ∣ a^(v+1)+b^(v+1) := by
    rw [← hv, mul_comm p, pow_mul, pow_mul]
    exact ho.add_dvd_pow_add_pow _ _
  change 0 < a^(v+1)+b^(v+1) at hx
  change (a^(v+1)+b^(v+1)).toNat.Prime at hp
  have hdiv : (a^(u+1)+b^(u+1)).toNat ∣ (a^(v+1)+b^(v+1)).toNat := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hx.le]
    exact hd
  have := hp.eq_one_or_self_of_dvd _ hdiv
  omega
