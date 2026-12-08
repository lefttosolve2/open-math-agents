import OMAReductions.R_mo_65487_R2
-- Step mo-65487.R2.H1: hypothesis H1 of reduction mo-65487.R2
-- Credit: @lennyRug

open ArithmeticFunction

namespace OMA.P_mo_65487_R2_H1

lemma geom_bound (p : ℕ) (hp : 3 ≤ p) : ∀ n : ℕ,
    2 * ∑ k ∈ Finset.range (n + 1), p ^ k < 3 * p ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h0 : 0 < p ^ n := pow_pos (by omega) n
    have h1 : 3 * p ^ n ≤ p ^ n * p := by nlinarith
    nlinarith

end OMA.P_mo_65487_R2_H1

open OMA.P_mo_65487_R2_H1 in
theorem OMA.solution : OMA.R_mo_65487_R2.H1 := by
  intro s hs hc h
  have hpp : IsPrimePow s := isPrimePow_iff_card_primeFactors_eq_one.mpr hc
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
  have hp3 : 3 ≤ p := by
    by_contra hlt
    have h2 := hp.two_le
    have : p = 2 := by omega
    subst this
    have he : Even (2 ^ k) := Nat.even_pow.2 ⟨even_two, hk.ne'⟩
    exact (Nat.not_even_iff_odd.2 hs) he
  rw [← pow_mul, sigma_one_apply_prime_pow hp] at h
  have := geom_bound p hp3 (k * 2)
  omega
