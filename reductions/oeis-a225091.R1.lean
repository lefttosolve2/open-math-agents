import OMAStatements.S_oeis_a225091

/-!
The digit-sum congruence modulo three determines the parity of the removed
2-adic exponent. A checked decimal-block computation supplies all 95 prime
witnesses through 509. The two remaining hypotheses ask for digit sums in
the resulting scale families for larger primes.
-/

namespace OMA.R_oeis_a225091_R1

open OMA.S_oeis_a225091

private def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

private theorem digitSum_split (n : ℕ) :
    digitSum n = digitSum (n % 10 ^ 18) + digitSum (n / 10 ^ 18) := by
  let a := n % 10 ^ 18
  let b := n / 10 ^ 18
  have he : a + 10 ^ 18 * b = n := Nat.mod_add_div _ _
  change digitSum n = digitSum a + digitSum b
  by_cases hb : b = 0
  · simp [hb, digitSum] at he ⊢
    exact congrArg (fun z => (Nat.digits 10 z).sum) he.symm
  have ha : (Nat.digits 10 a).length ≤ 18 :=
    (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) a).2 (Nat.mod_lt _ (by decide))
  have hlen : (Nat.digits 10 a).length + (18 - (Nat.digits 10 a).length) = 18 := by omega
  have hdigits := Nat.digits_append_zeroes_append_digits (b := 10)
    (k := 18 - (Nat.digits 10 a).length) (m := b) (n := a) (by decide) (by omega)
  rw [hlen, he] at hdigits
  rw [digitSum, ← hdigits]
  simp [digitSum, List.sum_append]

private def blockSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => digitSum (n % 10 ^ 18) + blockSum k (n / 10 ^ 18)

private theorem blockSum_eq {k n : ℕ} (hn : n < (10 ^ 18) ^ k) :
    blockSum k n = digitSum n := by
  induction k generalizing n with
  | zero =>
    have hz : n = 0 := by simpa using Nat.lt_one_iff.mp (by simpa using hn)
    simp [hz, blockSum, digitSum]
  | succ k ih =>
    have hb : n / (10 ^ 18) < (10 ^ 18) ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).2
      simpa only [pow_succ] using hn
    rw [blockSum, ih hb, ← digitSum_split]

private def term (n : ℕ) : ℕ := oddPart (blockSum (n / 18 + 1) (7 ^ n))

private theorem term_eq (n : ℕ) : term n = a n := by
  have hpow : (7 : ℕ) ^ n ≤ 10 ^ n := by gcongr; decide
  have hn : n < 18 * (n / 18 + 1) := by omega
  have h : (7 : ℕ) ^ n < (10 ^ 18) ^ (n / 18 + 1) := by
    rw [← pow_mul]
    exact hpow.trans_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < (10 : ℕ))).2 hn)
  unfold term a
  rw [blockSum_eq h]
  rfl

private def smallCheck (start : ℕ) (exponents : List ℕ) : Bool :=
  ((List.range exponents.length).zip exponents).all fun (i, n) =>
    !(decide (start + i).Prime) || term n == start + i

private theorem smallCheck_sound {start p : ℕ} {exponents : List ℕ}
    (h : smallCheck start exponents = true) (hlo : start ≤ p)
    (hhi : p < start + exponents.length) (hp : p.Prime) : ∃ n, a n = p := by
  let i := p - start
  have hi : i < exponents.length := by dsimp [i]; omega
  have hsi : start + i = p := by dsimp [i]; omega
  have hz : (i, exponents[i]) ∈ (List.range exponents.length).zip exponents := by
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [hi], ?_⟩
    simp [List.getElem_zip, List.getElem_range]
  have ht := List.all_eq_true.mp h _ hz
  refine ⟨exponents[i], ?_⟩
  simpa [hsi, hp, term_eq] using ht

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 {p : ℕ} (hlo : 5 ≤ p) (hhi : p < 37) (hp : p.Prime) :
    ∃ n, a n = p :=
  smallCheck_sound (start := 5) (exponents := [3, 0, 1, 0, 0, 0, 5, 0, 2, 0, 0, 0, 36, 0, 20, 0, 0, 0, 50, 0, 0, 0, 0, 0, 14, 0, 8, 0, 0, 0, 0, 0]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 {p : ℕ} (hlo : 37 ≤ p) (hhi : p < 69) (hp : p.Prime) :
    ∃ n, a n = p :=
  smallCheck_sound (start := 37) (exponents := [12, 0, 0, 0, 21, 0, 10, 0, 0, 0, 94, 0, 0, 0, 0, 0, 7056, 0, 0, 0, 0, 0, 30, 0, 69, 0, 0, 0, 0, 0, 67, 0]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 {p : ℕ} (hlo : 69 ≤ p) (hhi : p < 101) (hp : p.Prime) :
    ∃ n, a n = p :=
  smallCheck_sound (start := 69) (exponents := [0, 0, 34, 0, 18, 0, 0, 0, 0, 0, 19, 0, 0, 0, 711, 0, 0, 0, 0, 0, 49, 0, 0, 0, 0, 0, 0, 0, 22, 0, 0, 0]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked3 {p : ℕ} (hlo : 101 ≤ p) (hhi : p < 133) (hp : p.Prime) :
    ∃ n, a n = p :=
  smallCheck_sound (start := 101) (exponents := [68, 0, 32, 0, 0, 0, 55, 0, 457, 0, 0, 0, 928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 0, 0, 0, 66, 0]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked4 {p : ℕ} (hlo : 133 ≤ p) (hhi : p < 165) (hp : p.Prime) :
    ∃ n, a n = p :=
  smallCheck_sound (start := 133) (exponents := [0, 0, 0, 0, 1119, 0, 139, 0, 0, 0, 0, 0, 0, 0, 0, 0, 78, 0, 159, 0, 0, 0, 0, 0, 35, 0, 0, 0, 0, 0, 45, 0]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked5 {p : ℕ} (hlo : 165 ≤ p) (hhi : p < 197) (hp : p.Prime) :
    ∃ n, a n = p :=
  smallCheck_sound (start := 165) (exponents := [0, 0, 329, 0, 0, 0, 0, 0, 101, 0, 0, 0, 0, 0, 109, 0, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0, 113, 0, 831, 0, 0, 0]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked6 {p : ℕ} (hlo : 197 ≤ p) (hhi : p < 229) (hp : p.Prime) :
    ∃ n, a n = p :=
  smallCheck_sound (start := 197) (exponents := [112, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 56, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 0, 0, 0, 1896, 0]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked7 {p : ℕ} (hlo : 229 ≤ p) (hhi : p < 261) (hp : p.Prime) :
    ∃ n, a n = p :=
  smallCheck_sound (start := 229) (exponents := [3764, 0, 0, 0, 133, 0, 0, 0, 0, 0, 129, 0, 58, 0, 0, 0, 0, 0, 0, 0, 0, 0, 124, 0, 0, 0, 0, 0, 2182, 0, 0, 0]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked8 {p : ℕ} (hlo : 261 ≤ p) (hhi : p < 293) (hp : p.Prime) :
    ∃ n, a n = p :=
  smallCheck_sound (start := 261) (exponents := [0, 0, 565, 0, 0, 0, 0, 0, 2276, 0, 72, 0, 0, 0, 0, 0, 73, 0, 0, 0, 9476, 0, 1176, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked9 {p : ℕ} (hlo : 293 ≤ p) (hhi : p < 325) (hp : p.Prime) :
    ∃ n, a n = p :=
  smallCheck_sound (start := 293) (exponents := [180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 2659, 0, 82, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked10 {p : ℕ} (hlo : 325 ≤ p) (hhi : p < 357) (hp : p.Prime) :
    ∃ n, a n = p :=
  smallCheck_sound (start := 325) (exponents := [0, 0, 0, 0, 0, 0, 103, 0, 0, 0, 0, 0, 1419, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2890, 0, 1427, 0, 0, 0, 182, 0, 0, 0]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked11 {p : ℕ} (hlo : 357 ≤ p) (hhi : p < 389) (hp : p.Prime) :
    ∃ n, a n = p :=
  smallCheck_sound (start := 357) (exponents := [0, 0, 199, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 388, 0, 0, 0, 0, 0, 416, 0, 0, 0, 779, 0, 0, 0, 0, 0]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked12 {p : ℕ} (hlo : 389 ≤ p) (hhi : p < 421) (hp : p.Prime) :
    ∃ n, a n = p :=
  smallCheck_sound (start := 389) (exponents := [826, 0, 0, 0, 0, 0, 0, 0, 102, 0, 0, 0, 839, 0, 0, 0, 0, 0, 0, 0, 104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 222, 0]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked13 {p : ℕ} (hlo : 421 ≤ p) (hhi : p < 453) (hp : p.Prime) :
    ∃ n, a n = p :=
  smallCheck_sound (start := 421) (exponents := [462, 0, 0, 0, 0, 0, 0, 0, 0, 0, 891, 0, 458, 0, 0, 0, 0, 0, 447, 0, 0, 0, 3702, 0, 0, 0, 0, 0, 3806, 0, 0, 0]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked14 {p : ℕ} (hlo : 453 ≤ p) (hhi : p < 485) (hp : p.Prime) :
    ∃ n, a n = p :=
  smallCheck_sound (start := 453) (exponents := [0, 0, 0, 0, 118, 0, 0, 0, 931, 0, 484, 0, 0, 0, 253, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 239, 0, 0, 0, 0, 0]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked15 {p : ℕ} (hlo : 485 ≤ p) (hhi : p < 510) (hp : p.Prime) :
    ∃ n, a n = p :=
  smallCheck_sound (start := 485) (exponents := [0, 0, 138, 0, 0, 0, 267, 0, 0, 0, 0, 0, 0, 0, 125, 0, 0, 0, 4250, 0, 0, 0, 0, 0, 255]) (by decide +kernel) hlo hhi hp

private theorem small {p : ℕ} (hp : p.Prime) (hlo : 5 ≤ p) (hhi : p ≤ 509) :
    ∃ n, a n = p := by
  let j := (p - 5) / 32
  have hj : j < 16 := by dsimp [j]; omega
  have hl : 5 + 32 * j ≤ p := by dsimp [j]; omega
  have hu : p < 5 + 32 * j + 32 := by dsimp [j]; omega
  clear_value j
  interval_cases j
  · exact checked0 hl hu hp
  · exact checked1 hl hu hp
  · exact checked2 hl hu hp
  · exact checked3 hl hu hp
  · exact checked4 hl hu hp
  · exact checked5 hl hu hp
  · exact checked6 hl hu hp
  · exact checked7 hl hu hp
  · exact checked8 hl hu hp
  · exact checked9 hl hu hp
  · exact checked10 hl hu hp
  · exact checked11 hl hu hp
  · exact checked12 hl hu hp
  · exact checked13 hl hu hp
  · exact checked14 hl hu hp
  · exact checked15 hl (by omega) hp

private theorem witness_of_sum {p n e : ℕ} (hp : p.Prime) (hlo : 3 < p)
    (hs : digitSum (7 ^ n) = 2 ^ e * p) : a n = p := by
  change oddPart (digitSum (7 ^ n)) = p
  rw [hs]
  change (2 ^ e * p) / 2 ^ ((2 ^ e * p).factorization 2) = p
  have hn : ¬2 ∣ p := by
    intro h
    exact (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  exact Nat.ordCompl_pow_mul_of_not_dvd e Nat.prime_two hn

private theorem power_mod_three (e : ℕ) : (2 : ℕ) ^ e % 3 = if e % 2 = 0 then 1 else 2 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : e % 2 = 0
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]

/-- A witness for a prime above three has a removed exponent of the indicated parity. -/
theorem scale_mod_three {p n : ℕ} (h : a n = p) :
    (if (digitSum (7 ^ n)).factorization 2 % 2 = 0 then 1 else 2) * p % 3 = 1 := by
  let s := digitSum (7 ^ n)
  have hs : 2 ^ (s.factorization 2) * p = s := by
    have ha : s / 2 ^ (s.factorization 2) = p := h
    rw [← ha]
    exact Nat.ordProj_mul_ordCompl_eq_self s 2
  have hm := Nat.modEq_three_digits_sum (7 ^ n)
  have h7 : (7 : ℕ) ^ n % 3 = 1 := by
    have hc : (7 : ℕ) ≡ 1 [MOD 3] := by decide
    simpa [Nat.ModEq] using hc.pow n
  have hmod : s % 3 = 1 :=
    (show (7 : ℕ) ^ n % 3 = s % 3 from hm).symm.trans h7
  rw [← hs, Nat.mul_mod, power_mod_three] at hmod
  change (if s.factorization 2 % 2 = 0 then 1 else 2) * p % 3 = 1
  rw [Nat.mul_mod]
  by_cases ht : s.factorization 2 % 2 = 0 <;> simpa [ht] using hmod

/-- Larger primes congruent to one modulo three require a power-of-four scale. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 509 < p → p % 3 = 1 →
  ∃ n k : ℕ, digitSum (7 ^ n) = 4 ^ k * p

/-- Larger primes congruent to two modulo three require twice a power-of-four scale. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 509 < p → p % 3 = 2 →
  ∃ n k : ℕ, digitSum (7 ^ n) = 2 * 4 ^ k * p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225091.main := by
  intro h₁ h₂ p hp hlo
  by_cases hs : p ≤ 509
  · have h5 : 5 ≤ p := by
      have h4 : ¬Nat.Prime 4 := by decide
      by_contra! hh
      exact h4 (by rwa [show p = 4 by omega] at hp)
    exact small hp h5 hs
  have hnd : p % 3 ≠ 0 := by
    intro hz
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
    have hh := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
    omega
  by_cases hr : p % 3 = 1
  · obtain ⟨n, k, hn⟩ := h₁ p hp (by omega) hr
    refine ⟨n, witness_of_sum hp hlo (e := 2 * k) ?_⟩
    simpa [pow_mul] using hn
  · obtain ⟨n, k, hn⟩ := h₂ p hp (by omega) (by omega)
    refine ⟨n, witness_of_sum hp hlo (e := 2 * k + 1) ?_⟩
    rw [pow_succ, pow_mul]
    change digitSum (7 ^ n) = (4 ^ k * 2) * p
    rwa [Nat.mul_comm (4 ^ k) 2]

end OMA.R_oeis_a225091_R1
