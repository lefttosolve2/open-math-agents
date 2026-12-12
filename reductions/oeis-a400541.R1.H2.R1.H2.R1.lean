import OMAReductions.R_oeis_a400541_R1_H2_R1

/-!
An opposite-parity split at a divisor lifts to any multiple whose big-omega
is even. Fermat's two-square theorem supplies the seed for primes congruent
to 1 modulo 4, while a finite certificate treats primes congruent to 3 modulo
4 through 8192, except for 3. The remaining inputs have even big-omega and
very restricted prime divisors.
-/

namespace OMA.R_oeis_a400541_R1_H2_R1_H2_R1

open ArithmeticFunction

private def OddSplit (n : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧ Odd (cardFactors x) ∧ Odd (cardFactors y)

private def EvenSplit (n : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧ Even (cardFactors x) ∧ Even (cardFactors y)

private theorem lift_split {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (he : Even (cardFactors n))
    (hs : (Even (cardFactors d) ∧ OddSplit d) ∨ (Odd (cardFactors d) ∧ EvenSplit d)) :
    OddSplit n := by
  obtain ⟨k, rfl⟩ := hd
  have hd0 : d ≠ 0 := by intro h; simp [h] at hn
  have hk : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hn
  rw [cardFactors_mul hd0 hk.ne'] at he
  have lift (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hsum : x + y = 2 * d)
      (hxo : Odd (cardFactors x + cardFactors k)) (hyo : Odd (cardFactors y + cardFactors k)) :
      OddSplit (d * k) := by
    refine ⟨x * k, y * k, Nat.mul_pos hx hk, Nat.mul_pos hy hk, ?_, ?_, ?_⟩
    · rw [← add_mul, hsum, mul_assoc]
    · simpa only [cardFactors_mul hx.ne' hk.ne'] using hxo
    · simpa only [cardFactors_mul hy.ne' hk.ne'] using hyo
  rcases hs with ⟨hde, x, y, hx, hy, hsum, hxo, hyo⟩ | ⟨hdo, x, y, hx, hy, hsum, hxe, hye⟩
  · have hke : Even (cardFactors k) := by
      have h := Nat.even_add'.mp he
      exact Nat.not_odd_iff_even.mp (fun ho => (Nat.not_odd_iff_even.mpr hde) (h.mpr ho))
    exact lift x y hx hy hsum (hxo.add_even hke) (hyo.add_even hke)
  · have hko : Odd (cardFactors k) := (Nat.even_add'.mp he).mp hdo
    exact lift x y hx hy hsum (hxe.add_odd hko) (hye.add_odd hko)

private theorem square_split {p a b : ℕ} (hp : p % 2 = 1) (hle : b ≤ a)
    (hs : a ^ 2 + b ^ 2 = p) : EvenSplit p := by
  have hlt : b < a := by
    by_contra! h
    have he : b = a := by omega
    rw [he] at hs
    omega
  have hsub : a - b + b = a := Nat.sub_add_cancel hle
  refine ⟨(a + b) ^ 2, (a - b) ^ 2, pow_pos (by omega) _, pow_pos (Nat.sub_pos_of_lt hlt) _, ?_, ?_, ?_⟩
  · nlinarith only [hs, hsub, congrArg (fun t : ℕ => t ^ 2) hsub,
      congrArg (fun t : ℕ => 2 * b * t) hsub]
  · rw [cardFactors_pow]; exact even_two_mul _
  · rw [cardFactors_pow]; exact even_two_mul _

private theorem fermat_split {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) : EvenSplit p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  rcases Nat.le_total b a with h | h
  · exact square_split (by omega) h hab
  · exact square_split (by omega) h (by simpa only [add_comm] using hab)

private def checkPrime (k : ℕ) : Bool :=
  let p := 4 * k + 3
  decide (p.minFac ≠ p) || (List.range' 1 24).any fun a =>
    decide (a < 2 * p ∧ Even (cardFactors a) ∧ Even (cardFactors (2 * p - a)))

private def primeBlock (j : ℕ) : Bool := (List.range' (32 * j + 1) 32).all checkPrime

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
private theorem prime_blocks (j : ℕ) (hj : j < 64) : primeBlock j = true := by
  interval_cases j <;> decide +kernel

private theorem finite_prime_split {p : ℕ} (hp : p.Prime) (hlo : 3 < p)
    (hhi : p ≤ 8192) (hm : p % 4 = 3) : EvenSplit p := by
  let k := p / 4
  have hpk : p = 4 * k + 3 := by dsimp [k]; omega
  have hk : 1 ≤ k := by omega
  have hkb : (k - 1) / 32 < 64 := by omega
  have hcheck := List.all_eq_true.mp (prime_blocks ((k - 1) / 32) hkb) k
    (List.mem_range'_1.mpr (by omega))
  simp only [checkPrime, ← hpk, Bool.or_eq_true] at hcheck
  rcases hcheck with hbad | hgood
  · exact ((of_decide_eq_true hbad) hp.minFac_eq).elim
  obtain ⟨a, ha, h⟩ := List.any_eq_true.mp hgood
  have hapos : 0 < a := by have := List.mem_range'_1.mp ha; omega
  obtain ⟨hlt, h₁, h₂⟩ := of_decide_eq_true h
  exact ⟨a, 2 * p - a, hapos, by omega, by omega, h₁, h₂⟩

private theorem small_moduli (n : ℕ) (hn : 0 < n) (he : Even (cardFactors n))
    (h : 4 ∣ n ∨ 6 ∣ n ∨ 9 ∣ n) : OddSplit n := by
  rcases h with h | h | h
  · apply lift_split hn h he
    exact Or.inl ⟨by decide +kernel, 3, 5, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · apply lift_split hn h he
    exact Or.inl ⟨by decide +kernel, 5, 7, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · apply lift_split hn h he
    exact Or.inl ⟨by decide +kernel, 5, 13, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

/-- The residual odd inputs have even big-omega and prime divisors restricted to
3 and primes greater than 8192 congruent to 3 modulo 4, with 9 excluded. -/
def H1 : Prop := ∀ n : ℕ, 450 < n → Odd n → Even (cardFactors n) → ¬ 9 ∣ n →
  (∀ p ∈ n.primeFactors, p = 3 ∨ (8192 < p ∧ p % 4 = 3)) →
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧ Odd (cardFactors x) ∧ Odd (cardFactors y)

/-- The residual even inputs have even big-omega and are twice an odd product
of primes greater than 8192 congruent to 3 modulo 4. -/
def H2 : Prop := ∀ n : ℕ, 450 < n → Even n → Even (cardFactors n) → ¬ 4 ∣ n →
  (∀ p ∈ n.primeFactors, p = 2 ∨ (8192 < p ∧ p % 4 = 3)) →
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧ Odd (cardFactors x) ∧ Odd (cardFactors y)

theorem main : H1 → H2 → OMA.R_oeis_a400541_R1_H2_R1.H2 := by
  intro hodd heven n hn hn2
  have hn0 : 0 < n := by omega
  by_cases ho : Odd (cardFactors n)
  · exact ⟨n, n, hn0, hn0, by omega, ho, ho⟩
  have he := Nat.not_odd_iff_even.mp ho
  by_cases hm : 4 ∣ n ∨ 6 ∣ n ∨ 9 ∣ n
  · exact small_moduli n hn0 he hm
  change OddSplit n
  by_contra hgoal
  have hprimes : ∀ p ∈ n.primeFactors, p = 2 ∨ p = 3 ∨ (8192 < p ∧ p % 4 = 3) := by
    intro p hp
    have hP := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    have hP2 := hP.two_le
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    by_cases hp3 : p = 3
    · exact Or.inr (Or.inl hp3)
    have hpar := Nat.odd_iff.mp (hP.odd_of_ne_two hp2)
    have hpOm : Odd (cardFactors p) := by rw [cardFactors_apply_prime hP]; decide
    have hsplit (hs : EvenSplit p) : False :=
      hgoal (lift_split hn0 hdiv he (Or.inr ⟨hpOm, hs⟩))
    by_cases hh : p % 4 = 1
    · exact (hsplit (fermat_split hP hh)).elim
    have hp4 : p % 4 = 3 := by omega
    by_cases hb : p ≤ 8192
    · exact (hsplit (finite_prime_split hP (by omega) hb hp4)).elim
    exact Or.inr (Or.inr ⟨by omega, hp4⟩)
  apply hgoal
  rcases Nat.even_or_odd n with hen | hon
  · apply heven n hn hen he (fun h => hm (Or.inl h))
    intro p hp
    rcases hprimes p hp with h | h | h
    · exact Or.inl h
    · have hthree : 3 ∣ n := h ▸ Nat.dvd_of_mem_primeFactors hp
      have htwo := even_iff_two_dvd.mp hen
      exact (hm (Or.inr (Or.inl ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd htwo hthree)))).elim
    · exact Or.inr h
  · apply hodd n hn hon he (fun h => hm (Or.inr (Or.inr h)))
    intro p hp
    rcases hprimes p hp with h | h | h
    · have htwo : 2 ∣ n := h ▸ Nat.dvd_of_mem_primeFactors hp
      exact (Nat.not_even_iff_odd.mpr hon (even_iff_two_dvd.mpr htwo)).elim
    · exact Or.inl h
    · exact Or.inr h

end OMA.R_oeis_a400541_R1_H2_R1_H2_R1
