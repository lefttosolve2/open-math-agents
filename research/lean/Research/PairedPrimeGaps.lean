import Research.PrimeDivisorsOfSolutions

/-!
# The gap between two prime divisors of an A327468 solution

Suppose m = u pᵉ qᶠ divides kᵐ + k − 1, with primes p < q and h = q − p.
Frobenius removes a prime's own power from the exponent modulo that prime.
The remaining prime is congruent to h+1 modulo p−1, and to 1−h modulo q−1.
This produces separate bounds involving f for p, and e for q.
-/

namespace A327468

private theorem strip_power {k p e r : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (he : 0 < e)
    (sol : p ^ e * r ∣ k ^ (p ^ e * r) + k - 1) :
    ((k : ZMod p) ^ r) + ((k - 1 : ℕ) : ZMod p) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := ((dvd_pow_self p he.ne').trans (dvd_mul_right (p ^ e) r)).trans sol
  rw [show k ^ (p ^ e * r) + k - 1 = k ^ (p ^ e * r) + (k - 1) by omega,
    ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, pow_mul, ZMod.pow_card_pow] at h
  exact h

private theorem forward_power {p q h : ℕ} [Fact p.Prime] (hgap : q = p + h)
    (x : ZMod p) (f : ℕ) : x ^ (q ^ f) = x ^ ((h + 1) ^ f) := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ q, pow_mul, ih, pow_succ (h+1), pow_mul]
    rw [hgap, pow_add, ZMod.pow_card, pow_succ']

private theorem backward_power {p q h : ℕ} [Fact q.Prime] (hgap : q = p + h) (hh : 0 < h)
    (x : (ZMod q)ˣ) (e : ℕ) : x ^ (p ^ e) = x ^ ((-((h-1 : ℕ) : ℤ)) ^ e) := by
  have top (y : (ZMod q)ˣ) : y ^ p = y ^ (-((h-1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, show p + (h - 1) = q - 1 by omega, ZMod.units_pow_card_sub_one_eq_one]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ p, pow_mul, top, ih, ← zpow_mul, pow_succ]

/-- Any two prime power factors give three tests on the primes in terms of their gap. -/
theorem prime_gap_tests {k u p q e f h : ℕ} (hk : 3 ≤ k) (hu : 0 < u)
    (hp : p.Prime) (hq : q.Prime) (he : 0 < e) (hf : 0 < f) (hh : 0 < h)
    (hgap : q = p + h) (sol : u * p ^ e * q ^ f ∣ k ^ (u * p ^ e * q ^ f) + k - 1) :
    p ∣ k ^ (u * (h+1) ^ f) + k - 1 ∧
    (Even e → q ∣ k ^ (u * (h-1) ^ e) + k - 1) ∧
    (Odd e → q ∣ (k-1) * k ^ (u * (h-1) ^ e) + 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hk' : 1 ≤ k := by omega
  have sp := strip_power hk' hp he (r := u * q ^ f) (by convert sol using 1 <;> ring_nf)
  have sq := strip_power hk' hq hf (r := u * p ^ e) (by convert sol using 1 <;> ring_nf)
  rw [pow_mul, forward_power hgap] at sp
  constructor
  · rw [show k ^ (u * (h+1)^f) + k - 1 = k ^ (u * (h+1)^f) + (k-1) by omega,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, pow_mul]
    exact sp
  rw [pow_mul] at sq
  have hkn : (k : ZMod q) ≠ 0 := by
    intro h
    simp only [h, zero_pow hu.ne', zero_pow (pow_ne_zero e hp.ne_zero), Nat.cast_sub hk',
      Nat.cast_one, zero_sub, zero_add] at sq
    exact one_ne_zero (neg_eq_zero.mp sq)
  let x := Units.mk0 ((k : ZMod q) ^ u) (pow_ne_zero _ hkn)
  have key := backward_power hgap hh x e
  constructor
  · intro ev
    rw [ev.neg_pow, ← Nat.cast_pow, zpow_natCast] at key
    have hv := congrArg (fun v : (ZMod q)ˣ => (v : ZMod q)) key
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, x] at hv
    rw [show k ^ (u * (h-1)^e) + k - 1 = k ^ (u * (h-1)^e) + (k-1) by omega,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, pow_mul, ← hv]
    exact sq
  · intro od
    rw [od.neg_pow, zpow_neg, ← Nat.cast_pow, zpow_natCast] at key
    have hc : x ^ (p ^ e) * x ^ ((h - 1) ^ e) = 1 := by rw [key]; simp
    have hz := congrArg (fun v : (ZMod q)ˣ => (v : ZMod q)) hc
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, x] at hz
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, pow_mul]
    linear_combination (((k : ZMod q)^u)^((h-1)^e)) * sq - hz

/-- The larger of a pair of twin primes is bounded without either exponent appearing. -/
theorem twin_prime_bound {k u p q e f : ℕ} (hk : 3 ≤ k) (hu : 0 < u)
    (hp : p.Prime) (hq : q.Prime) (he : 0 < e) (hf : 0 < f) (hgap : q = p + 2)
    (sol : u * p ^ e * q ^ f ∣ k ^ (u * p ^ e * q ^ f) + k - 1) :
    q ∣ k ^ u + k - 1 ∨ q ∣ (k - 1) * k ^ u + 1 := by
  have hs := prime_gap_tests hk hu hp hq he hf (by decide : 0 < 2) hgap sol
  rcases Nat.even_or_odd e with ev | od
  · exact Or.inl (by simpa using hs.2.1 ev)
  · exact Or.inr (by simpa using hs.2.2 od)

/-- Allowing any bounded cofactor and unrestricted exponents still gives only
finitely many solutions supported on a pair of twin primes and that cofactor. -/
theorem finite_twin_cofactors {k : ℕ} (hk : 3 ≤ k) (U : ℕ) :
    Set.Finite {m : ℕ | m ∣ k ^ m + k - 1 ∧ ∃ u p q e f : ℕ,
      0 < u ∧ u ≤ U ∧ p.Prime ∧ q.Prime ∧ 0 < e ∧ 0 < f ∧ q = p + 2 ∧ m = u * p ^ e * q ^ f} := by
  let B := U + k ^ U + k + (k - 1) * k ^ U + 1
  apply (finite_smooth_solutions hk (Finset.range (B + 1))).subset
  rintro m ⟨sol, u, p, q, e, f, hu, huU, hp, hq, he, hf, hgap, rfl⟩
  have pos := Nat.mul_pos (Nat.mul_pos hu (pow_pos hp.pos e)) (pow_pos hq.pos f)
  have hkpow := Nat.pow_le_pow_right (by omega : 0 < k) huU
  have hqB : q ≤ B := by
    rcases twin_prime_bound hk hu hp hq he hf hgap sol with hd | hd
    · have hle := Nat.le_of_dvd (by omega : 0 < k ^ u + k - 1) hd
      dsimp [B]
      omega
    · have hle := Nat.le_of_dvd (Nat.succ_pos _) hd
      have hm := Nat.mul_le_mul_left (k - 1) hkpow
      dsimp [B]
      omega
  refine ⟨pos, sol, ?_⟩
  intro r hr
  obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
  apply Finset.mem_range.mpr
  rcases hrp.dvd_mul.mp hrd with h | h
  · rcases hrp.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd hu h
      dsimp [B]
      omega
    · have hr := (Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow h)
      omega
  · have hr := (Nat.prime_dvd_prime_iff_eq hrp hq).mp (hrp.dvd_of_dvd_pow h)
    omega

/-- In a bounded gap, bounding either exponent suffices to bound the larger
prime. Thus both exponents must grow along any such pairs tending to infinity. -/
theorem bound_prime_of_bounded_gap {k u p q e f h U H E : ℕ} (hk : 3 ≤ k) (hu : 0 < u)
    (hp : p.Prime) (hq : q.Prime) (he : 0 < e) (hf : 0 < f) (hh : 0 < h)
    (hgap : q = p + h) (sol : u * p ^ e * q ^ f ∣ k ^ (u * p ^ e * q ^ f) + k - 1)
    (huU : u ≤ U) (hhH : h ≤ H) (hE : e ≤ E ∨ f ≤ E) :
    q ≤ k ^ (U * (H+1)^E) * k + k + H + 1 := by
  obtain ⟨left, rightEven, rightOdd⟩ := prime_gap_tests hk hu hp hq he hf hh hgap sol
  let A := k ^ (U * (H+1)^E)
  change q ≤ A * k + k + H + 1
  have large : A ≤ A * k := by simpa using Nat.mul_le_mul_left A (by omega : 1 ≤ k)
  have power {x t : ℕ} (hx : x ≤ H+1) (ht : t ≤ E) : k ^ (u * x^t) ≤ A := by
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul huU
      ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right (by omega) ht)))
  rcases hE with heE | hfE
  · have ht := power (by omega : h - 1 ≤ H + 1) heE
    rcases Nat.even_or_odd e with ev | od
    · have hb := Nat.le_of_dvd (by omega : 0 < k ^ (u * (h-1)^e) + k - 1) (rightEven ev)
      omega
    · have hb := Nat.le_of_dvd (Nat.succ_pos _) (rightOdd od)
      have hm : (k - 1) * k ^ (u * (h-1)^e) ≤ A * k := by
        rw [Nat.mul_comm A]
        exact Nat.mul_le_mul (Nat.sub_le ..) ht
      omega
  · have ht := power (by omega : h + 1 ≤ H + 1) hfE
    have hb := Nat.le_of_dvd (by omega : 0 < k ^ (u * (h+1)^f) + k - 1) left
    omega

/-- At base eight, a solution with exactly two distinct prime factors cannot
have twin primes for those factors. There is no bound on their exponents. -/
theorem base_eight_no_twin_powers {p q e f : ℕ}
    (hp : p.Prime) (hq : q.Prime) (he : 0 < e) (hf : 0 < f) (hgap : q = p + 2) :
    ¬ p ^ e * q ^ f ∣ 8 ^ (p ^ e * q ^ f) + 7 := by
  intro sol
  have sol' : 1 * p ^ e * q ^ f ∣ 8 ^ (1 * p ^ e * q ^ f) + 8 - 1 := by simpa using sol
  obtain ⟨sm, evenQ, oddQ⟩ := prime_gap_tests (by decide : 3 ≤ 8) (by decide : 0 < 1)
    hp hq he hf (by decide : 0 < 2) hgap sol'
  have pos : 0 < p ^ e * q ^ f := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have dq : q ^ f ∣ 7 ^ (q - 1) - 1 :=
    prime_power_bound (by decide : 3 ≤ 8) pos sol hq hf (dvd_mul_left _ _)
  have dp : p ^ e ∣ 7 ^ (p - 1) - 1 :=
    prime_power_bound (by decide : 3 ≤ 8) pos sol hp he (dvd_mul_right _ _)
  have hq3 : q ≠ 3 := by have := hp.two_le; omega
  rcases Nat.even_or_odd e with ev | od
  · have h15 : q ∣ 3 * 5 := by simpa using evenQ ev
    rcases hq.dvd_mul.mp h15 with h3 | h5
    · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3)
    · have hq5 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5
      have hp3 : p = 3 := by omega
      subst p
      obtain ⟨a, ha⟩ := ev
      have h2 : 2 ≤ e := by omega
      have bad := (pow_dvd_pow 3 h2).trans dp
      norm_num at bad
  · have h57 : q ∣ 3 * 19 := by simpa using oddQ od
    rcases hq.dvd_mul.mp h57 with h3 | h19
    · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3)
    · have hq19 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h19
      have hp17 : p = 17 := by omega
      subst q
      subst p
      have hf1 : f = 1 := by
        by_contra! hn
        have bad := (pow_dvd_pow 19 (by omega : 2 ≤ f)).trans dq
        norm_num at bad
      subst f
      norm_num at sm

#print axioms prime_gap_tests
#print axioms twin_prime_bound
#print axioms finite_twin_cofactors
#print axioms bound_prime_of_bounded_gap
#print axioms base_eight_no_twin_powers

end A327468
