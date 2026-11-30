import OMAReductions.R_mo_315770_R1
import Mathlib

-- Reduction mo-315770.R1.H2.R1 of step mo-315770.R1.H2 (MathOverflow 315770, n not a prime power).
-- Each H becomes its own step once this file is accepted. Proving both closes the step.
--
-- H2 is the remaining hard case; main proves: exactly two distinct prime factors, n = 2pq,
-- n = 4pq, and every n caught by the prime-power cofactor criterion (about 92% of all n).
--
-- What main proves outright (lemmas below, namespace OMA.MO315770):
--   n = p^a q^b with primes p < q, a, b >= 1 (not_int_of_two_prime_pows);
--   n = 2 p q and n = 4 p q with odd primes p < q (size bounds: the sum lies below 1 or
--   strictly between 1 and 2, with a finite check for small p);
--   every n with k | n, a prime power q^e dividing n/k + 1, k <= q^e and
--   n < (q^e + k)(q^e - 1): then q^e divides d + 1 for exactly one divisor d, so the sum has
--   negative q-adic valuation (not_int_of_large_prime_pow_cofactor).
--
-- What is left:
--   H1 is the family n = 2pqr, a finite threshold check per p. For odd primes p < q < r the
--       sum is below 2 always, and below 1 once p >= 23.
--   H2: n with at least three distinct prime factors, not 2pq, 4pq or 2pqr, and not caught
--       by the cofactor criterion.
--
-- Tested: the step has no counterexample for 1 <= n < 6*10^10 (float search, 17 near hits
-- checked exactly). H1 and H2 are sub-cases of the step, so they are tested on the same range.
--
-- Source: Z.-W. Sun, MathOverflow 315770, conjecture (i); open.

namespace OMA.MO315770

/-- Criterion: if a prime power `q ^ e` divides `d + 1` for exactly one divisor `d` of `n`,
then `∑_{d ∣ n} 1 / (d + 1)` is not an integer. -/
theorem not_int_of_unique (n q e d0 : ℕ) (hq : q.Prime) (hd0 : d0 ∈ n.divisors)
    (h0 : q ^ e ∣ d0 + 1) (he : 0 < e) (hu : ∀ d ∈ n.divisors, q ^ e ∣ d + 1 → d = d0) (z : ℤ) :
    ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  have : Fact q.Prime := ⟨hq⟩
  intro h
  have hz : padicNorm q (z : ℚ) ≤ 1 := padicNorm.of_int z
  rw [← h, ← Finset.add_sum_erase _ _ hd0] at hz
  have cast : ∀ d : ℕ, ((d : ℚ) + 1) = (((d + 1 : ℕ) : ℤ) : ℚ) := by intro d; push_cast; ring
  have hqpos : (0 : ℚ) < (q : ℚ) ^ e := by have := hq.pos; positivity
  have hne : ∀ d : ℕ, padicNorm q ((d : ℚ) + 1) ≠ 0 := by
    intro d; rw [cast]; exact padicNorm.nonzero (by exact_mod_cast Nat.succ_ne_zero d)
  have hmain : (q : ℚ) ^ e ≤ padicNorm q (1 / ((d0 : ℚ) + 1)) := by
    have h1 : padicNorm q ((d0 : ℚ) + 1) ≤ (q : ℚ) ^ (-(e : ℤ)) := by
      rw [cast]; exact (padicNorm.dvd_iff_norm_le).mp (by exact_mod_cast h0)
    have hp : 0 < padicNorm q ((d0 : ℚ) + 1) := lt_of_le_of_ne (padicNorm.nonneg _) (hne d0).symm
    rw [padicNorm.div, padicNorm.one, le_div_iff₀ hp]
    calc (q : ℚ) ^ e * padicNorm q ((d0 : ℚ) + 1) ≤ (q : ℚ) ^ e * (q : ℚ) ^ (-(e : ℤ)) :=
          mul_le_mul_of_nonneg_left h1 hqpos.le
      _ = 1 := by rw [zpow_neg, zpow_natCast]; exact mul_inv_cancel₀ hqpos.ne'
  have hrest : padicNorm q (∑ d ∈ n.divisors.erase d0, (1 : ℚ) / ((d : ℚ) + 1)) < (q : ℚ) ^ e := by
    apply padicNorm.sum_lt' _ hqpos
    intro d hd
    have hd' := Finset.mem_erase.mp hd
    have h1 : ¬ padicNorm q ((d : ℚ) + 1) ≤ (q : ℚ) ^ (-(e : ℤ)) := by
      rw [cast]; intro hc
      have := (padicNorm.dvd_iff_norm_le (p := q) (n := e) (z := ((d + 1 : ℕ) : ℤ))).mpr hc
      exact hd'.1 (hu d hd'.2 (by exact_mod_cast this))
    have hp : 0 < padicNorm q ((d : ℚ) + 1) := lt_of_le_of_ne (padicNorm.nonneg _) (hne d).symm
    rw [padicNorm.div, padicNorm.one, div_lt_iff₀ hp]
    have h2 := not_le.mp h1
    calc (1 : ℚ) = (q : ℚ) ^ e * (q : ℚ) ^ (-(e : ℤ)) := by
          rw [zpow_neg, zpow_natCast]; exact (mul_inv_cancel₀ hqpos.ne').symm
      _ < (q : ℚ) ^ e * padicNorm q ((d : ℚ) + 1) := mul_lt_mul_of_pos_left h2 hqpos
  have hneq : padicNorm q (1 / ((d0 : ℚ) + 1)) ≠
      padicNorm q (∑ d ∈ n.divisors.erase d0, (1 : ℚ) / ((d : ℚ) + 1)) := by
    intro hc; rw [hc] at hmain; exact absurd hmain (not_le.mpr hrest)
  rw [padicNorm.add_eq_max_of_ne hneq] at hz
  have h1 : (q : ℚ) ^ e ≤ 1 := hmain.trans ((le_max_left _ _).trans hz)
  have h2 : (1 : ℚ) < (q : ℚ) ^ e := one_lt_pow₀ (by exact_mod_cast hq.one_lt) he.ne'
  exact absurd h1 (not_le.mpr h2)

/-- Generalisation with a cofactor `k`: if `k ∣ n`, the prime power `q ^ e` divides `n / k + 1`,
`k ≤ q ^ e` and `n < (q ^ e + k) * (q ^ e - 1)`, the sum is not an integer.
-/
theorem not_int_of_large_prime_pow_cofactor (n k q e : ℕ) (hn : 0 < n) (hk : k ∣ n)
    (hq : q.Prime) (he : 0 < e) (hdvd : q ^ e ∣ n / k + 1) (hkQ : k ≤ q ^ e)
    (hbig : n < (q ^ e + k) * (q ^ e - 1)) (z : ℤ) :
    ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  obtain ⟨m, rfl⟩ := hk
  have hkpos : 0 < k := Nat.pos_of_mul_pos_right hn
  have hm : k * m / k = m := Nat.mul_div_cancel_left m hkpos
  rw [hm] at hdvd
  refine not_int_of_unique (k * m) q e m hq
    (Nat.mem_divisors.mpr ⟨Dvd.intro_left k rfl, hn.ne'⟩) hdvd he ?_ z
  intro d hd hdq
  obtain ⟨⟨c, hc⟩, -⟩ := Nat.mem_divisors.mp hd
  have hQ : 1 ≤ q ^ e := Nat.one_le_pow _ _ hq.pos
  generalize q ^ e = Q at hdvd hkQ hbig hdq hQ
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, Nat.mul_zero] at hc; omega
    · exact h
  have hint : (Q : ℤ) ∣ (c : ℤ) - k := by
    have h1 : (Q : ℤ) ∣ (c : ℤ) * ((d : ℤ) + 1) := Dvd.dvd.mul_left (by exact_mod_cast hdq) _
    have h2 : (Q : ℤ) ∣ (k : ℤ) * ((m : ℤ) + 1) := Dvd.dvd.mul_left (by exact_mod_cast hdvd) _
    have h3 : (k : ℤ) * m = d * c := by exact_mod_cast hc
    have h4 : (c : ℤ) - k = c * ((d : ℤ) + 1) - k * ((m : ℤ) + 1) := by linarith
    rw [h4]; exact dvd_sub h1 h2
  rcases Nat.lt_trichotomy c k with hlt | heq | hgt
  · exfalso
    have h5 : (Q : ℤ) ∣ (k : ℤ) - c := by
      have := (dvd_neg (a := (Q : ℤ))).mpr hint; rwa [neg_sub] at this
    have := Int.le_of_dvd (by omega) h5
    omega
  · subst heq
    have : c * m = c * d := by rw [hc]; ring
    exact (Nat.eq_of_mul_eq_mul_left hcpos this).symm
  · exfalso
    have h5 := Int.le_of_dvd (by omega) hint
    have h6 : Q + k ≤ c := by omega
    have h7 : Q - 1 ≤ d := by
      have := Nat.le_of_dvd (by omega) hdq; omega
    have : (Q + k) * (Q - 1) ≤ k * m := by
      rw [hc, Nat.mul_comm d c]; exact Nat.mul_le_mul h6 h7
    omega

/-- Size criterion: the sum is positive, so a value below `1` is not an integer. -/
theorem not_int_of_lt_one (n : ℕ) (hn : 0 < n)
    (hlt : ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) < 1) (z : ℤ) :
    ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro h
  have hpos : 0 < ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) :=
    Finset.sum_pos (fun d _ => by positivity) ⟨n, Nat.mem_divisors_self n hn.ne'⟩
  rw [h] at hpos hlt
  have h1 : 0 < z := by exact_mod_cast hpos
  have h2 : z < 1 := by exact_mod_cast hlt
  omega

/-- A value strictly between two consecutive integers is not an integer. -/
theorem not_int_of_between (n : ℕ) (m : ℤ)
    (h1 : (m : ℚ) < ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1))
    (h2 : ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) < m + 1) (z : ℤ) :
    ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro h
  rw [h] at h1 h2
  have h3 : m < z := by exact_mod_cast h1
  have h4 : z < m + 1 := by exact_mod_cast h2
  omega

/-- For `a ≥ 2` the divisors `1, 2, 4` already push the sum above `1`. -/
theorem one_lt_sum_of_four_dvd (a b p : ℕ) (hp : p.Prime) (ha : 2 ≤ a) :
    1 < ∑ d ∈ (2 ^ a * p ^ b).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hn : 2 ^ a * p ^ b ≠ 0 := by have := hp.pos; positivity
  have h4 : 4 ∣ 2 ^ a * p ^ b := Dvd.dvd.mul_right (pow_dvd_pow 2 ha : 2 ^ 2 ∣ 2 ^ a) _
  have hsub : ({1, 2, 4} : Finset ℕ) ⊆ (2 ^ a * p ^ b).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, hn⟩
    rcases hd with rfl | rfl | rfl
    · exact one_dvd _
    · exact Dvd.dvd.trans (by norm_num) h4
    · exact h4
  calc (1 : ℚ) < ∑ d ∈ ({1, 2, 4} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

open Finset

theorem inner_bound (x q : ℚ) (hx : 1 ≤ x) (hq : 5 ≤ q) (n : ℕ) :
    ∑ j ∈ range (n + 1), 1 / (x * q ^ j + 1) ≤ 1 / (x + 1) + 1 / (4 * x) - 1 / (4 * x * q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hQ : 1 ≤ q ^ n := one_le_pow₀ (by linarith)
    have hX : 0 < x * q ^ n * q := by positivity
    have key : 1 / (x * q ^ (n + 1) + 1) ≤ 1 / (4 * x * q ^ n) - 1 / (4 * x * q ^ (n + 1)) := by
      rw [show 1 / (4 * x * q ^ n) - 1 / (4 * x * q ^ (n + 1)) = (q - 1) / (4 * (x * q ^ n * q)) by
        field_simp; ring]
      rw [pow_succ, ← mul_assoc]
      calc 1 / (x * q ^ n * q + 1) ≤ 1 / (x * q ^ n * q) :=
            one_div_le_one_div_of_le hX (by linarith)
        _ = 4 / (4 * (x * q ^ n * q)) := by field_simp
        _ ≤ (q - 1) / (4 * (x * q ^ n * q)) := by gcongr; linarith
    linarith

theorem outer_bound (n : ℕ) :
    ∑ i ∈ range (n + 2), (1 / ((2 : ℚ) ^ i + 1) + 1 / (4 * 2 ^ i)) ≤ 11 / 6 - 5 / (8 * 2 ^ n) := by
  induction n with
  | zero => norm_num [sum_range_succ]
  | succ n ih =>
    rw [sum_range_succ]
    have hT : (0 : ℚ) < 2 ^ n := by positivity
    have key : 1 / ((2 : ℚ) ^ (n + 2) + 1) + 1 / (4 * 2 ^ (n + 2))
        ≤ 5 / (8 * 2 ^ n) - 5 / (8 * 2 ^ (n + 1)) := by
      rw [show (2 : ℚ) ^ (n + 2) = 4 * 2 ^ n by ring, show (2 : ℚ) ^ (n + 1) = 2 * 2 ^ n by ring]
      have h1 : 1 / (4 * (2 : ℚ) ^ n + 1) ≤ 1 / (4 * 2 ^ n) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : 5 / (8 * (2 : ℚ) ^ n) - 5 / (8 * (2 * 2 ^ n)) = 1 / (4 * 2 ^ n) + 1 / (4 * (4 * 2 ^ n)) := by
        field_simp; ring
      linarith
    linarith

theorem sum_lt_two_of_two_pow_mul_prime_pow (a b p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ d ∈ (2 ^ a * p ^ b).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 2 := by
  rw [Nat.divisors_mul, Finset.mul_def]
  refine lt_of_le_of_lt (sum_image_le_of_nonneg (fun u _ => by positivity)) ?_
  rw [sum_product, Nat.sum_divisors_prime_pow Nat.prime_two]
  simp_rw [Nat.sum_divisors_prime_pow hp]
  push_cast
  have hq : (5 : ℚ) ≤ p := by exact_mod_cast h5
  have step : ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1), 1 / ((2 : ℚ) ^ i * (p : ℚ) ^ j + 1)
      ≤ ∑ i ∈ range (a + 1), (1 / ((2 : ℚ) ^ i + 1) + 1 / (4 * 2 ^ i)) := by
    apply sum_le_sum
    intro i _
    have h := inner_bound ((2 : ℚ) ^ i) p (one_le_pow₀ (by norm_num)) hq b
    have : 0 ≤ 1 / (4 * (2 : ℚ) ^ i * (p : ℚ) ^ b) := by positivity
    linarith
  have mono : ∑ i ∈ range (a + 1), (1 / ((2 : ℚ) ^ i + 1) + 1 / (4 * 2 ^ i))
      ≤ ∑ i ∈ range (a + 2), (1 / ((2 : ℚ) ^ i + 1) + 1 / (4 * 2 ^ i)) := by
    rw [sum_range_succ _ (a + 1)]
    have : 0 ≤ 1 / ((2 : ℚ) ^ (a + 1) + 1) + 1 / (4 * 2 ^ (a + 1)) := by positivity
    linarith
  have h3 := outer_bound a
  have h4 : 0 < 5 / (8 * (2 : ℚ) ^ a) := by positivity
  linarith

theorem lower2_closed (p : ℕ) (hp : 11 ≤ p) (b : ℕ) :
    ∑ j ∈ Finset.range (b + 1),
      ((1 : ℚ) / ((p : ℚ) ^ j + 1) + 1 / (2 * (p : ℚ) ^ j + 1)) ≤
      5 / 6 + (3 / 2) / ((p : ℚ) - 1) - (3 / 2) / (((p : ℚ) - 1) * (p : ℚ) ^ b) := by
  have hp' : (11 : ℚ) ≤ p := by exact_mod_cast hp
  induction b with
  | zero =>
    simp
    have h1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    field_simp
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hq : (0 : ℚ) < (p : ℚ) ^ (n + 1) := by positivity
    have h1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    have ha : (1 : ℚ) / ((p : ℚ) ^ (n + 1) + 1) ≤ 1 / (p : ℚ) ^ (n + 1) := by
      apply one_div_le_one_div_of_le hq; linarith
    have hb : (1 : ℚ) / (2 * (p : ℚ) ^ (n + 1) + 1) ≤ (1 / 2) / (p : ℚ) ^ (n + 1) := by
      rw [div_le_div_iff₀ (by positivity) hq]; linarith
    have key : (3 / 2 : ℚ) / (((p : ℚ) - 1) * (p : ℚ) ^ n) - (3 / 2) / (((p : ℚ) - 1) * (p : ℚ) ^ (n + 1))
        = (3 / 2) / (p : ℚ) ^ (n + 1) := by
      rw [pow_succ]
      have : (0 : ℚ) < (p : ℚ) ^ n := by positivity
      field_simp
    have : (1 : ℚ) / (p : ℚ) ^ (n + 1) + (1 / 2) / (p : ℚ) ^ (n + 1) = (3 / 2) / (p : ℚ) ^ (n + 1) := by
      ring
    linarith

theorem sum_lt_one_of_two_mul_prime_pow (b p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) :
    ∑ d ∈ (2 * p ^ b).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 1 := by
  have hcop : Nat.Coprime 2 (p ^ b) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_primes Nat.prime_two hp]
    omega
  have e : ∑ d ∈ (2 * p ^ b).divisors, (1 : ℚ) / ((d : ℚ) + 1) =
      ∑ x ∈ Nat.divisors 2 ×ˢ Nat.divisors (p ^ b), (1 : ℚ) / (((x.1 * x.2 : ℕ) : ℚ) + 1) := by
    rw [Nat.Coprime.divisors_mul hcop, Finset.sum_map]
    exact Finset.sum_attach (Nat.divisors 2 ×ˢ Nat.divisors (p ^ b))
      (fun x : ℕ × ℕ => (1 : ℚ) / (((x.1 * x.2 : ℕ) : ℚ) + 1))
  rw [e, Finset.sum_product, Nat.Prime.divisors Nat.prime_two, Nat.divisors_prime_pow hp]
  rw [Finset.sum_pair (by norm_num), ← Finset.sum_add_distrib, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.cast_mul, Nat.cast_pow, one_mul,
    Nat.cast_ofNat]
  have h := lower2_closed p h11 b
  have hp' : (11 : ℚ) ≤ p := by exact_mod_cast h11
  have h1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h2 : (3 / 2 : ℚ) / ((p : ℚ) - 1) ≤ 3 / 20 := by
    rw [div_le_iff₀ h1]; linarith
  have h3 : (0 : ℚ) < (3 / 2) / (((p : ℚ) - 1) * (p : ℚ) ^ b) := by positivity
  linarith

/-- For `p = 5` or `p = 7` and `b ≥ 1` the divisors `1, 2, p, 2p` push the sum above `1`. -/
theorem one_lt_sum_of_two_mul_small (b p : ℕ) (hp : p = 5 ∨ p = 7) (hb : 1 ≤ b) :
    1 < ∑ d ∈ (2 * p ^ b).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hppos : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  have hn : 2 * p ^ b ≠ 0 := by positivity
  have hpd : p ∣ p ^ b := dvd_pow_self p (by omega)
  have hsub : ({1, 2, p, 2 * p} : Finset ℕ) ⊆ (2 * p ^ b).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, hn⟩
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact Dvd.intro _ rfl
    · exact Dvd.dvd.mul_left hpd 2
    · exact Nat.mul_dvd_mul_left 2 hpd
  calc (1 : ℚ) < ∑ d ∈ ({1, 2, p, 2 * p} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rcases hp with rfl | rfl
        · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton]
          norm_num
        · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton]
          norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

/-- The family `n = 2 ^ a * p ^ b` with `p ≥ 5` prime, `a ≥ 1`, `b ≥ 1`: the sum lies strictly
between `1` and `2`, or strictly between `0` and `1`, so it is not an integer. -/
theorem not_int_of_two_pow_mul_prime_pow (a b p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (z : ℤ) :
    ∑ d ∈ (2 ^ a * p ^ b).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  have hup := sum_lt_two_of_two_pow_mul_prime_pow a b p hp h5
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · obtain rfl : a = 1 := by omega
    rw [pow_one] at hup ⊢
    rcases Nat.lt_or_ge p 11 with hlt | hge
    · have hp57 : p = 5 ∨ p = 7 := by
        interval_cases p <;> first | omega | (exfalso; revert hp; decide)
      exact not_int_of_between _ 1 (by exact_mod_cast one_lt_sum_of_two_mul_small b p hp57 hb)
        (by rw [show ((1 : ℤ) : ℚ) + 1 = 2 by norm_num]; exact hup) z
    · have hlt1 := sum_lt_one_of_two_mul_prime_pow b p hp hge
      have hpos : 0 < ∑ d ∈ (2 * p ^ b).divisors, (1 : ℚ) / ((d : ℚ) + 1) :=
        Finset.sum_pos (fun d _ => by positivity)
          ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by have := hp.pos; positivity⟩⟩
      exact not_int_of_between _ 0 (by exact_mod_cast hpos) (by rw [show ((0 : ℤ) : ℚ) + 1 = 1 by norm_num]; exact hlt1) z
  · exact not_int_of_between _ 1 (by exact_mod_cast one_lt_sum_of_four_dvd a b p hp ha2)
      (by rw [show ((1 : ℤ) : ℚ) + 1 = 2 by norm_num]; exact hup) z

open Finset

theorem odd5_inner_bound (x q : ℚ) (hx : 1 ≤ x) (hq : 7 ≤ q) (n : ℕ) :
    ∑ j ∈ range (n + 1), 1 / (x * q ^ j + 1) ≤ 1 / (x + 1) + 1 / (6 * x) - 1 / (6 * x * q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hQ : 1 ≤ q ^ n := one_le_pow₀ (by linarith)
    have hX : 0 < x * q ^ n * q := by positivity
    have key : 1 / (x * q ^ (n + 1) + 1) ≤ 1 / (6 * x * q ^ n) - 1 / (6 * x * q ^ (n + 1)) := by
      rw [show 1 / (6 * x * q ^ n) - 1 / (6 * x * q ^ (n + 1)) = (q - 1) / (6 * (x * q ^ n * q)) by
        field_simp; ring]
      rw [pow_succ, ← mul_assoc]
      calc 1 / (x * q ^ n * q + 1) ≤ 1 / (x * q ^ n * q) :=
            one_div_le_one_div_of_le hX (by linarith)
        _ = 6 / (6 * (x * q ^ n * q)) := by field_simp
        _ ≤ (q - 1) / (6 * (x * q ^ n * q)) := by gcongr; linarith
    linarith

theorem odd5_outer_bound (x : ℚ) (hx : 5 ≤ x) (n : ℕ) :
    ∑ i ∈ range (n + 1), (1 / (x ^ i + 1) + 1 / (6 * x ^ i)) ≤ 23 / 24 - 7 / (24 * x ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    have hT : 1 ≤ x ^ n := one_le_pow₀ (by linarith)
    have hX : 0 < x ^ n * x := by positivity
    have key : 1 / (x ^ (n + 1) + 1) + 1 / (6 * x ^ (n + 1))
        ≤ 7 / (24 * x ^ n) - 7 / (24 * x ^ (n + 1)) := by
      rw [pow_succ]
      have h1 : 1 / (x ^ n * x + 1) ≤ 1 / (x ^ n * x) :=
        one_div_le_one_div_of_le hX (by linarith)
      have h2 : 7 / (24 * x ^ n) - 7 / (24 * (x ^ n * x)) = 7 * (x - 1) / (24 * (x ^ n * x)) := by
        field_simp
      have h3 : 1 / (x ^ n * x) + 1 / (6 * (x ^ n * x)) = 28 / (24 * (x ^ n * x)) := by
        field_simp; ring
      have h4 : 28 / (24 * (x ^ n * x)) ≤ 7 * (x - 1) / (24 * (x ^ n * x)) := by
        gcongr; linarith
      linarith
    linarith

theorem sum_lt_one_of_odd_prime_pows (a b p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h5 : 5 ≤ p) (hpq : p < q) :
    ∑ d ∈ (p ^ a * q ^ b).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 1 := by
  have h7 : 7 ≤ q := by
    have h6 : 6 ≤ q := by omega
    rcases h6.eq_or_lt with h | h
    · subst h; norm_num at hq
    · omega
  rw [Nat.divisors_mul, Finset.mul_def]
  refine lt_of_le_of_lt (sum_image_le_of_nonneg (fun u _ => by positivity)) ?_
  rw [sum_product, Nat.sum_divisors_prime_pow hp]
  simp_rw [Nat.sum_divisors_prime_pow hq]
  push_cast
  have hpQ : (5 : ℚ) ≤ p := by exact_mod_cast h5
  have hqQ : (7 : ℚ) ≤ q := by exact_mod_cast h7
  have step : ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1), 1 / ((p : ℚ) ^ i * (q : ℚ) ^ j + 1)
      ≤ ∑ i ∈ range (a + 1), (1 / ((p : ℚ) ^ i + 1) + 1 / (6 * (p : ℚ) ^ i)) := by
    apply sum_le_sum
    intro i _
    have h := odd5_inner_bound ((p : ℚ) ^ i) q (one_le_pow₀ (by linarith)) hqQ b
    have : 0 ≤ 1 / (6 * (p : ℚ) ^ i * (q : ℚ) ^ b) := by positivity
    linarith
  have h3 := odd5_outer_bound (p : ℚ) hpQ a
  have h4 : 0 < 7 / (24 * (p : ℚ) ^ a) := by positivity
  linarith

open Finset

theorem three_inner_bound (x q : ℚ) (hx : 1 ≤ x) (hq : 17 ≤ q) (n : ℕ) :
    ∑ j ∈ range (n + 1), 1 / (x * q ^ j + 1) ≤ 1 / (x + 1) + 1 / (16 * x) - 1 / (16 * x * q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hQ : 1 ≤ q ^ n := one_le_pow₀ (by linarith)
    have hX : 0 < x * q ^ n * q := by positivity
    have key : 1 / (x * q ^ (n + 1) + 1) ≤ 1 / (16 * x * q ^ n) - 1 / (16 * x * q ^ (n + 1)) := by
      rw [show 1 / (16 * x * q ^ n) - 1 / (16 * x * q ^ (n + 1)) = (q - 1) / (16 * (x * q ^ n * q)) by
        field_simp; ring]
      rw [pow_succ, ← mul_assoc]
      calc 1 / (x * q ^ n * q + 1) ≤ 1 / (x * q ^ n * q) :=
            one_div_le_one_div_of_le hX (by linarith)
        _ = 16 / (16 * (x * q ^ n * q)) := by field_simp
        _ ≤ (q - 1) / (16 * (x * q ^ n * q)) := by gcongr; linarith
    linarith

theorem three_outer_bound (n : ℕ) :
    ∑ i ∈ range (n + 3), (1 / ((3 : ℚ) ^ i + 1) + 1 / (16 * 3 ^ i))
      ≤ 1439 / 1440 - 17 / (32 * 3 ^ (n + 2)) := by
  induction n with
  | zero => norm_num [sum_range_succ]
  | succ n ih =>
    rw [sum_range_succ]
    have hT : (0 : ℚ) < 3 ^ n := by positivity
    have key : 1 / ((3 : ℚ) ^ (n + 3) + 1) + 1 / (16 * 3 ^ (n + 3))
        ≤ 17 / (32 * 3 ^ (n + 2)) - 17 / (32 * 3 ^ (n + 1 + 2)) := by
      rw [show (3 : ℚ) ^ (n + 3) = 27 * 3 ^ n by ring, show (3 : ℚ) ^ (n + 2) = 9 * 3 ^ n by ring]
      have h1 : 1 / (27 * (3 : ℚ) ^ n + 1) ≤ 1 / (27 * 3 ^ n) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : 17 / (32 * (9 * (3 : ℚ) ^ n)) - 17 / (32 * (27 * 3 ^ n))
          = 1 / (27 * 3 ^ n) + 1 / (16 * (27 * 3 ^ n)) := by
        field_simp; ring
      linarith
    linarith

theorem sum_lt_one_of_three_pow_mul_prime_pow (a b q : ℕ) (hq : q.Prime) (h17 : 17 ≤ q) :
    ∑ d ∈ (3 ^ a * q ^ b).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 1 := by
  rw [Nat.divisors_mul, Finset.mul_def]
  refine lt_of_le_of_lt (sum_image_le_of_nonneg (fun u _ => by positivity)) ?_
  rw [sum_product, Nat.sum_divisors_prime_pow Nat.prime_three]
  simp_rw [Nat.sum_divisors_prime_pow hq]
  push_cast
  have hq' : (17 : ℚ) ≤ q := by exact_mod_cast h17
  have step : ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1), 1 / ((3 : ℚ) ^ i * (q : ℚ) ^ j + 1)
      ≤ ∑ i ∈ range (a + 1), (1 / ((3 : ℚ) ^ i + 1) + 1 / (16 * 3 ^ i)) := by
    apply sum_le_sum
    intro i _
    have h := three_inner_bound ((3 : ℚ) ^ i) q (one_le_pow₀ (by norm_num)) hq' b
    have : 0 ≤ 1 / (16 * (3 : ℚ) ^ i * (q : ℚ) ^ b) := by positivity
    linarith
  have mono : ∑ i ∈ range (a + 1), (1 / ((3 : ℚ) ^ i + 1) + 1 / (16 * 3 ^ i))
      ≤ ∑ i ∈ range (a + 3), (1 / ((3 : ℚ) ^ i + 1) + 1 / (16 * 3 ^ i)) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
  have h3 := three_outer_bound a
  have h4 : 0 < 17 / (32 * (3 : ℚ) ^ (a + 2)) := by positivity
  linarith

/-- Odd `n = p ^ a * q ^ b` with primes `5 ≤ p < q`: the sum is below `1`. -/
theorem not_int_of_odd_prime_pows (a b p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h5 : 5 ≤ p) (hpq : p < q) (z : ℤ) :
    ∑ d ∈ (p ^ a * q ^ b).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z :=
  not_int_of_lt_one _ (by have := hp.pos; have := hq.pos; positivity)
    (sum_lt_one_of_odd_prime_pows a b p q hp hq h5 hpq) z

/-- `n = 3 ^ a * q ^ b` with a prime `q ≥ 17`: the sum is below `1`. -/
theorem not_int_of_three_pow_mul_prime_pow (a b q : ℕ) (hq : q.Prime) (h17 : 17 ≤ q) (z : ℤ) :
    ∑ d ∈ (3 ^ a * q ^ b).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z :=
  not_int_of_lt_one _ (by have := hq.pos; positivity)
    (sum_lt_one_of_three_pow_mul_prime_pow a b q hq h17) z

open Finset

theorem oddtwo_inner_bound (x q : ℚ) (hx : 1 ≤ x) (hq : 5 ≤ q) (n : ℕ) :
    ∑ j ∈ range (n + 1), 1 / (x * q ^ j + 1) ≤ 1 / (x + 1) + 1 / (4 * x) - 1 / (4 * x * q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hQ : 1 ≤ q ^ n := one_le_pow₀ (by linarith)
    have hX : 0 < x * q ^ n * q := by positivity
    have key : 1 / (x * q ^ (n + 1) + 1) ≤ 1 / (4 * x * q ^ n) - 1 / (4 * x * q ^ (n + 1)) := by
      rw [show 1 / (4 * x * q ^ n) - 1 / (4 * x * q ^ (n + 1)) = (q - 1) / (4 * (x * q ^ n * q)) by
        field_simp; ring]
      rw [pow_succ, ← mul_assoc]
      calc 1 / (x * q ^ n * q + 1) ≤ 1 / (x * q ^ n * q) :=
            one_div_le_one_div_of_le hX (by linarith)
        _ = 4 / (4 * (x * q ^ n * q)) := by field_simp
        _ ≤ (q - 1) / (4 * (x * q ^ n * q)) := by gcongr; linarith
    linarith

theorem oddtwo_outer_bound (n : ℕ) :
    ∑ i ∈ range (n + 1), (1 / ((3 : ℚ) ^ i + 1) + 1 / (4 * 3 ^ i))
      ≤ 3 / 4 + 5 / 8 - 5 / (8 * 3 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    have hT : (0 : ℚ) < 3 ^ n := by positivity
    have key : 1 / ((3 : ℚ) ^ (n + 1) + 1) + 1 / (4 * 3 ^ (n + 1))
        ≤ 5 / (8 * 3 ^ n) - 5 / (8 * 3 ^ (n + 1)) := by
      rw [show (3 : ℚ) ^ (n + 1) = 3 * 3 ^ n by ring]
      have h1 : 1 / (3 * (3 : ℚ) ^ n + 1) ≤ 1 / (3 * 3 ^ n) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : 5 / (8 * (3 : ℚ) ^ n) - 5 / (8 * (3 * 3 ^ n))
          = 1 / (3 * 3 ^ n) + 1 / (4 * (3 * 3 ^ n)) := by
        field_simp; ring
      linarith
    linarith

theorem sum_lt_two_of_three_pow_mul (a b q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q) :
    ∑ d ∈ (3 ^ a * q ^ b).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 2 := by
  rw [Nat.divisors_mul, Finset.mul_def]
  refine lt_of_le_of_lt (sum_image_le_of_nonneg (fun u _ => by positivity)) ?_
  rw [sum_product, Nat.sum_divisors_prime_pow Nat.prime_three]
  simp_rw [Nat.sum_divisors_prime_pow hq]
  push_cast
  have hq' : (5 : ℚ) ≤ q := by exact_mod_cast h5
  have step : ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1), 1 / ((3 : ℚ) ^ i * (q : ℚ) ^ j + 1)
      ≤ ∑ i ∈ range (a + 1), (1 / ((3 : ℚ) ^ i + 1) + 1 / (4 * 3 ^ i)) := by
    apply sum_le_sum
    intro i _
    have h := oddtwo_inner_bound ((3 : ℚ) ^ i) q (one_le_pow₀ (by norm_num)) hq' b
    have : 0 ≤ 1 / (4 * (3 : ℚ) ^ i * (q : ℚ) ^ b) := by positivity
    linarith
  have h3 := oddtwo_outer_bound a
  have h4 : 0 < 5 / (8 * (3 : ℚ) ^ a) := by positivity
  linarith

theorem seven_closed (b : ℕ) :
    ∑ j ∈ Finset.range (b + 1),
      ((1 : ℚ) / ((7 : ℚ) ^ j + 1) + 1 / (3 * (7 : ℚ) ^ j + 1)) ≤
      35 / 36 - (2 / 9) / (7 : ℚ) ^ b := by
  induction b with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hq : (0 : ℚ) < (7 : ℚ) ^ (n + 1) := by positivity
    have ha : (1 : ℚ) / ((7 : ℚ) ^ (n + 1) + 1) ≤ 1 / (7 : ℚ) ^ (n + 1) := by
      apply one_div_le_one_div_of_le hq; linarith
    have hb : (1 : ℚ) / (3 * (7 : ℚ) ^ (n + 1) + 1) ≤ (1 / 3) / (7 : ℚ) ^ (n + 1) := by
      rw [div_le_div_iff₀ (by positivity) hq]; linarith
    have key : (2 / 9 : ℚ) / (7 : ℚ) ^ n - (2 / 9) / (7 : ℚ) ^ (n + 1)
        = (4 / 3) / (7 : ℚ) ^ (n + 1) := by
      rw [pow_succ]
      have : (0 : ℚ) < (7 : ℚ) ^ n := by positivity
      field_simp
      ring
    have : (1 : ℚ) / (7 : ℚ) ^ (n + 1) + (1 / 3) / (7 : ℚ) ^ (n + 1) = (4 / 3) / (7 : ℚ) ^ (n + 1) := by
      ring
    linarith

theorem sum_lt_one_of_three_mul_seven_pow (b : ℕ) :
    ∑ d ∈ ((3 * 7 ^ b : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 1 := by
  have hp : Nat.Prime 7 := by norm_num
  have hcop : Nat.Coprime 3 (7 ^ b) := by
    apply Nat.Coprime.pow_right
    norm_num
  have e : ∑ d ∈ (3 * 7 ^ b : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) =
      ∑ x ∈ Nat.divisors 3 ×ˢ Nat.divisors (7 ^ b), (1 : ℚ) / (((x.1 * x.2 : ℕ) : ℚ) + 1) := by
    rw [Nat.Coprime.divisors_mul hcop, Finset.sum_map]
    exact Finset.sum_attach (Nat.divisors 3 ×ˢ Nat.divisors (7 ^ b))
      (fun x : ℕ × ℕ => (1 : ℚ) / (((x.1 * x.2 : ℕ) : ℚ) + 1))
  rw [e, Finset.sum_product, Nat.Prime.divisors Nat.prime_three, Nat.divisors_prime_pow hp]
  rw [Finset.sum_pair (by norm_num), ← Finset.sum_add_distrib, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.cast_mul, Nat.cast_pow, one_mul,
    Nat.cast_ofNat]
  have h := seven_closed b
  have h3 : (0 : ℚ) < (2 / 9) / (7 : ℚ) ^ b := by positivity
  linarith

/-- The sum grows along divisibility: the divisors of `m` are among those of `n`. -/
theorem sum_mono_of_dvd (m n : ℕ) (hmn : m ∣ n) (hn : n ≠ 0) :
    ∑ d ∈ m.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≤ ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hn hmn)
    (fun d _ _ => by positivity)

theorem sum_fifteen : ∑ d ∈ (15 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 1 := by
  rw [show (15 : ℕ).divisors = {1, 3, 5, 15} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

theorem sum_forty_five : 1 < ∑ d ∈ (45 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  rw [show (45 : ℕ).divisors = {1, 3, 5, 9, 15, 45} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

theorem sum_seventy_five : 1 < ∑ d ∈ (75 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  rw [show (75 : ℕ).divisors = {1, 3, 5, 15, 25, 75} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

theorem sum_sixty_three : 1 < ∑ d ∈ (63 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  rw [show (63 : ℕ).divisors = {1, 3, 7, 9, 21, 63} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

/-- `n = 3 ^ a * 5 ^ b` with `a, b ≥ 1`. -/
theorem not_int_of_three_pow_mul_five_pow (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℤ) :
    ∑ d ∈ (3 ^ a * 5 ^ b : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  have hn : (3 ^ a * 5 ^ b : ℕ) ≠ 0 := by positivity
  have hup := sum_lt_two_of_three_pow_mul a b 5 (by norm_num) (le_refl 5)
  have hbig : ∀ m : ℕ, m ∣ (3 ^ a * 5 ^ b : ℕ) → 1 < ∑ d ∈ m.divisors, (1 : ℚ) / ((d : ℚ) + 1) →
      ∑ d ∈ (3 ^ a * 5 ^ b : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := fun m hm h1 =>
    not_int_of_between _ 1 (by exact_mod_cast lt_of_lt_of_le h1 (sum_mono_of_dvd m _ hm hn))
      (by rw [show ((1 : ℤ) : ℚ) + 1 = 2 by norm_num]; exact hup) z
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · rcases Nat.lt_or_ge b 2 with hb2 | hb2
    · obtain rfl : a = 1 := by omega
      obtain rfl : b = 1 := by omega
      exact not_int_of_lt_one _ (by norm_num) (by simpa using sum_fifteen) z
    · exact hbig 75 (by
        have : (75 : ℕ) = 3 ^ 1 * 5 ^ 2 := by norm_num
        rw [this]; exact Nat.mul_dvd_mul (pow_dvd_pow 3 ha) (pow_dvd_pow 5 hb2)) sum_seventy_five
  · exact hbig 45 (by
      have : (45 : ℕ) = 3 ^ 2 * 5 ^ 1 := by norm_num
      rw [this]; exact Nat.mul_dvd_mul (pow_dvd_pow 3 ha2) (pow_dvd_pow 5 hb)) sum_forty_five

/-- `n = 3 ^ a * 7 ^ b` with `a, b ≥ 1`. -/
theorem not_int_of_three_pow_mul_seven_pow (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℤ) :
    ∑ d ∈ (3 ^ a * 7 ^ b : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  have hn : (3 ^ a * 7 ^ b : ℕ) ≠ 0 := by positivity
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · obtain rfl : a = 1 := by omega
    rw [pow_one]
    exact not_int_of_lt_one _ (by positivity) (sum_lt_one_of_three_mul_seven_pow b) z
  · have hup := sum_lt_two_of_three_pow_mul a b 7 (by norm_num) (by norm_num)
    have h63 : 63 ∣ (3 ^ a * 7 ^ b : ℕ) := by
      have : (63 : ℕ) = 3 ^ 2 * 7 ^ 1 := by norm_num
      rw [this]; exact Nat.mul_dvd_mul (pow_dvd_pow 3 ha2) (pow_dvd_pow 7 hb)
    exact not_int_of_between _ 1
      (by exact_mod_cast lt_of_lt_of_le sum_sixty_three (sum_mono_of_dvd 63 _ h63 hn))
      (by rw [show ((1 : ℤ) : ℚ) + 1 = 2 by norm_num]; exact hup) z

theorem nine_closed (Q : ℚ) (hQ : 11 ≤ Q) (b : ℕ) :
    ∑ j ∈ Finset.range (b + 1),
      ((1 : ℚ) / (Q ^ j + 1) + 1 / (3 * Q ^ j + 1) + 1 / (9 * Q ^ j + 1)) ≤
      17 / 20 + 13 / (9 * (Q - 1)) - 13 / (9 * (Q - 1)) / Q ^ b := by
  have hQ1 : (0 : ℚ) < Q - 1 := by linarith
  induction b with
  | zero =>
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hq : (0 : ℚ) < Q ^ (n + 1) := by positivity
    have ha : (1 : ℚ) / (Q ^ (n + 1) + 1) ≤ 1 / Q ^ (n + 1) := by
      apply one_div_le_one_div_of_le hq; linarith
    have hb : (1 : ℚ) / (3 * Q ^ (n + 1) + 1) ≤ (1 / 3) / Q ^ (n + 1) := by
      rw [div_le_div_iff₀ (by positivity) hq]; linarith
    have hc : (1 : ℚ) / (9 * Q ^ (n + 1) + 1) ≤ (1 / 9) / Q ^ (n + 1) := by
      rw [div_le_div_iff₀ (by positivity) hq]; linarith
    have key : 13 / (9 * (Q - 1)) / Q ^ n - 13 / (9 * (Q - 1)) / Q ^ (n + 1)
        = (13 / 9) / Q ^ (n + 1) := by
      rw [pow_succ]
      have : (0 : ℚ) < Q ^ n := by positivity
      have : (0 : ℚ) < Q := by linarith
      field_simp
    have : (1 : ℚ) / Q ^ (n + 1) + (1 / 3) / Q ^ (n + 1) + (1 / 9) / Q ^ (n + 1)
        = (13 / 9) / Q ^ (n + 1) := by
      ring
    linarith

theorem sum_lt_one_of_nine_mul_prime_pow (b q : ℕ) (hq : q.Prime) (h11 : 11 ≤ q) :
    ∑ d ∈ ((9 * q ^ b : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 1 := by
  have h3q : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
  have hcop : Nat.Coprime 9 (q ^ b) := by
    apply Nat.Coprime.pow_right
    have := Nat.Coprime.pow_left 2 h3q
    simpa using this
  have e : ∑ d ∈ (9 * q ^ b : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) =
      ∑ x ∈ Nat.divisors 9 ×ˢ Nat.divisors (q ^ b), (1 : ℚ) / (((x.1 * x.2 : ℕ) : ℚ) + 1) := by
    rw [Nat.Coprime.divisors_mul hcop, Finset.sum_map]
    exact Finset.sum_attach (Nat.divisors 9 ×ˢ Nat.divisors (q ^ b))
      (fun x : ℕ × ℕ => (1 : ℚ) / (((x.1 * x.2 : ℕ) : ℚ) + 1))
  have h9 : Nat.divisors 9 = {1, 3, 9} := by decide
  rw [e, Finset.sum_product_right, h9, Nat.divisors_prime_pow hq, Finset.sum_map]
  simp only [Finset.sum_insert (show (1 : ℕ) ∉ ({3, 9} : Finset ℕ) by decide),
    Finset.sum_pair (show (3 : ℕ) ≠ 9 by decide),
    Function.Embedding.coeFn_mk, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, one_mul,
    Nat.cast_ofNat, ← add_assoc]
  have hQ : (11 : ℚ) ≤ (q : ℚ) := by exact_mod_cast h11
  have h := nine_closed (q : ℚ) hQ b
  have hQ1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have hpos : (0 : ℚ) < 13 / (9 * ((q : ℚ) - 1)) / (q : ℚ) ^ b := by positivity
  have hC : 13 / (9 * ((q : ℚ) - 1)) ≤ 13 / 90 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

theorem sum_297 : 1 < ∑ d ∈ (297 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hsub : ({1, 3, 9, 11, 27, 33, 99, 297} : Finset ℕ) ⊆ (297 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc (1 : ℚ) < ∑ d ∈ ({1, 3, 9, 11, 27, 33, 99, 297} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

theorem sum_4563 : 1 < ∑ d ∈ (4563 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hsub : ({1, 3, 9, 13, 27, 39, 117, 169, 351, 507, 1521, 4563} : Finset ℕ) ⊆ (4563 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc (1 : ℚ) < ∑ d ∈ ({1, 3, 9, 13, 27, 39, 117, 169, 351, 507, 1521, 4563} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

theorem sum_1053 : 1 < ∑ d ∈ (1053 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hsub : ({1, 3, 9, 13, 27, 39, 81, 117, 351, 1053} : Finset ℕ) ⊆ (1053 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc (1 : ℚ) < ∑ d ∈ ({1, 3, 9, 13, 27, 39, 81, 117, 351, 1053} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

theorem sum_351 : ∑ d ∈ (351 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 1 := by
  rw [show (351 : ℕ).divisors = {1, 3, 9, 13, 27, 39, 117, 351} by decide +kernel]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

/-- For `a ≤ 2` and a prime `q ≥ 11`, `3 ^ a * q ^ b` divides `9 * q ^ b`, whose sum is below `1`. -/
theorem not_int_of_small_three_pow (a b q : ℕ) (hq : q.Prime) (h11 : 11 ≤ q) (ha : a ≤ 2) (z : ℤ) :
    ∑ d ∈ (3 ^ a * q ^ b : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  have hqpos := hq.pos
  have hdvd : (3 ^ a * q ^ b : ℕ) ∣ 9 * q ^ b := by
    have : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [this]; exact Nat.mul_dvd_mul (pow_dvd_pow 3 ha) (dvd_refl _)
  exact not_int_of_lt_one _ (by positivity)
    (lt_of_le_of_lt (sum_mono_of_dvd _ _ hdvd (by positivity))
      (sum_lt_one_of_nine_mul_prime_pow b q hq h11)) z

/-- `n = 3 ^ a * 11 ^ b` with `a, b ≥ 1`. -/
theorem not_int_of_three_pow_mul_eleven_pow (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℤ) :
    ∑ d ∈ (3 ^ a * 11 ^ b : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  rcases Nat.lt_or_ge a 3 with ha3 | ha3
  · exact not_int_of_small_three_pow a b 11 (by norm_num) (le_refl 11) (by omega) z
  · have hn : (3 ^ a * 11 ^ b : ℕ) ≠ 0 := by positivity
    have hup := sum_lt_two_of_three_pow_mul a b 11 (by norm_num) (by norm_num)
    have hd : 297 ∣ (3 ^ a * 11 ^ b : ℕ) := by
      have : (297 : ℕ) = 3 ^ 3 * 11 ^ 1 := by norm_num
      rw [this]; exact Nat.mul_dvd_mul (pow_dvd_pow 3 ha3) (pow_dvd_pow 11 hb)
    exact not_int_of_between _ 1
      (by exact_mod_cast lt_of_lt_of_le sum_297 (sum_mono_of_dvd 297 _ hd hn))
      (by rw [show ((1 : ℤ) : ℚ) + 1 = 2 by norm_num]; exact hup) z

/-- `n = 3 ^ a * 13 ^ b` with `a, b ≥ 1`. -/
theorem not_int_of_three_pow_mul_thirteen_pow (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℤ) :
    ∑ d ∈ (3 ^ a * 13 ^ b : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  have hn : (3 ^ a * 13 ^ b : ℕ) ≠ 0 := by positivity
  have hup := sum_lt_two_of_three_pow_mul a b 13 (by norm_num) (by norm_num)
  have hbig : ∀ m : ℕ, m ∣ (3 ^ a * 13 ^ b : ℕ) → 1 < ∑ d ∈ m.divisors, (1 : ℚ) / ((d : ℚ) + 1) →
      ∑ d ∈ (3 ^ a * 13 ^ b : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := fun m hm h1 =>
    not_int_of_between _ 1 (by exact_mod_cast lt_of_lt_of_le h1 (sum_mono_of_dvd m _ hm hn))
      (by rw [show ((1 : ℤ) : ℚ) + 1 = 2 by norm_num]; exact hup) z
  rcases Nat.lt_or_ge a 3 with ha3 | ha3
  · exact not_int_of_small_three_pow a b 13 (by norm_num) (by norm_num) (by omega) z
  · rcases Nat.lt_or_ge a 4 with ha4 | ha4
    · obtain rfl : a = 3 := by omega
      rcases Nat.lt_or_ge b 2 with hb2 | hb2
      · obtain rfl : b = 1 := by omega
        exact not_int_of_lt_one _ (by norm_num) (by simpa using sum_351) z
      · exact hbig 4563 (by
          have : (4563 : ℕ) = 3 ^ 3 * 13 ^ 2 := by norm_num
          rw [this]; exact Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow 13 hb2)) sum_4563
    · exact hbig 1053 (by
        have : (1053 : ℕ) = 3 ^ 4 * 13 ^ 1 := by norm_num
        rw [this]; exact Nat.mul_dvd_mul (pow_dvd_pow 3 ha4) (pow_dvd_pow 13 hb)) sum_1053

/-- Every odd `n` with exactly two distinct prime factors: `n = p ^ a * q ^ b`, `3 ≤ p < q` primes,
`a, b ≥ 1`. The sum is not an integer. -/
theorem not_int_of_odd_two_prime_pows (a b p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h3 : 3 ≤ p)
    (hpq : p < q) (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℤ) :
    ∑ d ∈ (p ^ a * q ^ b : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  rcases Nat.lt_or_ge p 5 with hp5 | hp5
  · have hp3 : p = 3 := by
      interval_cases p
      · rfl
      · exact absurd hp (by decide)
    subst hp3
    rcases Nat.lt_or_ge q 17 with hq17 | hq17
    · interval_cases q
      all_goals first
        | exact not_int_of_three_pow_mul_five_pow a b ha hb z
        | exact not_int_of_three_pow_mul_seven_pow a b ha hb z
        | exact not_int_of_three_pow_mul_eleven_pow a b ha hb z
        | exact not_int_of_three_pow_mul_thirteen_pow a b ha hb z
        | exact absurd hq (by decide)
    · exact not_int_of_three_pow_mul_prime_pow a b q hq hq17 z
  · exact not_int_of_odd_prime_pows a b p q hp hq hp5 hpq z

open Finset

theorem twothree_inner (x : ℚ) (hx : 0 < x) (n : ℕ) :
    ∑ j ∈ range (n + 1), 1 / (x * 3 ^ j + 1) ≤ 3 / (2 * x) - 1 / (2 * x * 3 ^ n) := by
  induction n with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one]
    have h : 1 / (x + 1) ≤ 1 / x := one_div_le_one_div_of_le hx (by linarith)
    have e : 3 / (2 * x) - 1 / (2 * x) = 1 / x := by ring
    linarith
  | succ n ih =>
    rw [sum_range_succ]
    have hX : 0 < x * 3 ^ (n + 1) := by positivity
    have h : 1 / (x * 3 ^ (n + 1) + 1) ≤ 1 / (x * 3 ^ (n + 1)) :=
      one_div_le_one_div_of_le hX (by linarith)
    have e : 1 / (x * 3 ^ (n + 1)) = 1 / (2 * x * 3 ^ n) - 1 / (2 * x * 3 ^ (n + 1)) := by
      rw [pow_succ]; ring
    linarith

theorem twothree_outer (n : ℕ) :
    ∑ i ∈ range (n + 1), 3 / (2 * (2 : ℚ) ^ i) ≤ 3 - 3 / (2 * 2 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    have e : 3 / (2 * (2 : ℚ) ^ (n + 1)) = 3 / (2 * 2 ^ n) - 3 / (2 * 2 ^ (n + 1)) := by
      rw [pow_succ]; ring
    linarith

theorem sum_lt_three_of_two_pow_mul_three_pow (a b : ℕ) :
    ∑ d ∈ ((2 ^ a * 3 ^ b : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 3 := by
  rw [Nat.divisors_mul, Finset.mul_def]
  refine lt_of_le_of_lt (sum_image_le_of_nonneg (fun u _ => by positivity)) ?_
  rw [sum_product, Nat.sum_divisors_prime_pow Nat.prime_two]
  simp_rw [Nat.sum_divisors_prime_pow Nat.prime_three]
  push_cast
  have step : ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1), 1 / ((2 : ℚ) ^ i * (3 : ℚ) ^ j + 1)
      ≤ ∑ i ∈ range (a + 1), 3 / (2 * (2 : ℚ) ^ i) := by
    apply sum_le_sum
    intro i _
    have h := twothree_inner ((2 : ℚ) ^ i) (by positivity) b
    have : 0 ≤ 1 / (2 * (2 : ℚ) ^ i * 3 ^ b) := by positivity
    linarith
  have h3 := twothree_outer a
  have h4 : 0 < 3 / (2 * (2 : ℚ) ^ a) := by positivity
  linarith

theorem threetwo_closed (n : ℕ) :
    ∑ j ∈ Finset.range (n + 2),
      ((1 : ℚ) / ((2 : ℚ) ^ j + 1) + 1 / (3 * (2 : ℚ) ^ j + 1)) ≤
      53 / 28 - (4 / 3) / (2 : ℚ) ^ (n + 1) := by
  induction n with
  | zero => norm_num [Finset.sum_range_succ]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hq : (0 : ℚ) < (2 : ℚ) ^ (n + 1 + 1) := by positivity
    have ha : (1 : ℚ) / ((2 : ℚ) ^ (n + 1 + 1) + 1) ≤ 1 / (2 : ℚ) ^ (n + 1 + 1) := by
      apply one_div_le_one_div_of_le hq; linarith
    have hb : (1 : ℚ) / (3 * (2 : ℚ) ^ (n + 1 + 1) + 1) ≤ (1 / 3) / (2 : ℚ) ^ (n + 1 + 1) := by
      rw [div_le_div_iff₀ (by positivity) hq]; linarith
    have key : (4 / 3 : ℚ) / (2 : ℚ) ^ (n + 1) - (4 / 3) / (2 : ℚ) ^ (n + 1 + 1)
        = (4 / 3) / (2 : ℚ) ^ (n + 1 + 1) := by
      rw [pow_succ (2 : ℚ) (n + 1)]
      have : (0 : ℚ) < (2 : ℚ) ^ (n + 1) := by positivity
      field_simp
      ring
    have : (1 : ℚ) / (2 : ℚ) ^ (n + 1 + 1) + (1 / 3) / (2 : ℚ) ^ (n + 1 + 1)
        = (4 / 3) / (2 : ℚ) ^ (n + 1 + 1) := by
      ring
    linarith

theorem sum_lt_two_of_three_mul_two_pow (a : ℕ) :
    ∑ d ∈ ((3 * 2 ^ a : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 2 := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have hcop : Nat.Coprime 3 (2 ^ a) := by
    apply Nat.Coprime.pow_right
    norm_num
  have e : ∑ d ∈ (3 * 2 ^ a : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) =
      ∑ x ∈ Nat.divisors 3 ×ˢ Nat.divisors (2 ^ a), (1 : ℚ) / (((x.1 * x.2 : ℕ) : ℚ) + 1) := by
    rw [Nat.Coprime.divisors_mul hcop, Finset.sum_map]
    exact Finset.sum_attach (Nat.divisors 3 ×ˢ Nat.divisors (2 ^ a))
      (fun x : ℕ × ℕ => (1 : ℚ) / (((x.1 * x.2 : ℕ) : ℚ) + 1))
  rw [e, Finset.sum_product, Nat.Prime.divisors Nat.prime_three, Nat.divisors_prime_pow hp]
  rw [Finset.sum_pair (by norm_num), ← Finset.sum_add_distrib, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.cast_mul, Nat.cast_pow, one_mul,
    Nat.cast_ofNat]
  have h := threetwo_closed a
  rw [Finset.sum_range_succ _ (a + 1)] at h
  have hnn : (0 : ℚ) ≤ (1 : ℚ) / ((2 : ℚ) ^ (a + 1) + 1) + 1 / (3 * (2 : ℚ) ^ (a + 1) + 1) := by
    positivity
  have h3 : (0 : ℚ) < (4 / 3) / (2 : ℚ) ^ (a + 1) := by positivity
  linarith

theorem eight_closed (n : ℕ) :
    ∑ j ∈ Finset.range (n + 3),
      ((1 : ℚ) / ((3 : ℚ) ^ j + 1) + 1 / (2 * (3 : ℚ) ^ j + 1) + 1 / (4 * (3 : ℚ) ^ j + 1)
        + 1 / (8 * (3 : ℚ) ^ j + 1)) ≤
      (1 / 2 + 1 / 3 + 1 / 5 + 1 / 9) + (1 / 4 + 1 / 7 + 1 / 13 + 1 / 25)
        + (1 / 10 + 1 / 19 + 1 / 37 + 1 / 73) + 5 / 48 - (15 / 16) / (3 : ℚ) ^ (n + 2) := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by ring, Finset.sum_range_succ]
    have hq : (0 : ℚ) < (3 : ℚ) ^ (n + 3) := by positivity
    have ha : (1 : ℚ) / ((3 : ℚ) ^ (n + 3) + 1) ≤ 1 / (3 : ℚ) ^ (n + 3) := by
      apply one_div_le_one_div_of_le hq; linarith
    have hb : (1 : ℚ) / (2 * (3 : ℚ) ^ (n + 3) + 1) ≤ (1 / 2) / (3 : ℚ) ^ (n + 3) := by
      rw [div_le_div_iff₀ (by positivity) hq]; linarith
    have hc : (1 : ℚ) / (4 * (3 : ℚ) ^ (n + 3) + 1) ≤ (1 / 4) / (3 : ℚ) ^ (n + 3) := by
      rw [div_le_div_iff₀ (by positivity) hq]; linarith
    have hd : (1 : ℚ) / (8 * (3 : ℚ) ^ (n + 3) + 1) ≤ (1 / 8) / (3 : ℚ) ^ (n + 3) := by
      rw [div_le_div_iff₀ (by positivity) hq]; linarith
    have key : (15 / 16) / (3 : ℚ) ^ (n + 2) - (15 / 16) / (3 : ℚ) ^ (n + 1 + 2)
        = (15 / 8) / (3 : ℚ) ^ (n + 3) := by
      rw [show n + 1 + 2 = n + 3 by ring, show n + 3 = (n + 2) + 1 by ring, pow_succ]
      have : (0 : ℚ) < (3 : ℚ) ^ (n + 2) := by positivity
      field_simp
      ring
    have : (1 : ℚ) / (3 : ℚ) ^ (n + 3) + (1 / 2) / (3 : ℚ) ^ (n + 3)
        + (1 / 4) / (3 : ℚ) ^ (n + 3) + (1 / 8) / (3 : ℚ) ^ (n + 3)
        = (15 / 8) / (3 : ℚ) ^ (n + 3) := by
      ring
    linarith

theorem sum_lt_two_of_eight_mul_three_pow (b : ℕ) :
    ∑ d ∈ ((8 * 3 ^ b : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 2 := by
  have hcop : Nat.Coprime 8 (3 ^ b) := by
    apply Nat.Coprime.pow_right
    decide
  have e : ∑ d ∈ (8 * 3 ^ b : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) =
      ∑ x ∈ Nat.divisors 8 ×ˢ Nat.divisors (3 ^ b),
        (1 : ℚ) / (((x.1 * x.2 : ℕ) : ℚ) + 1) := by
    rw [Nat.Coprime.divisors_mul hcop, Finset.sum_map]
    exact Finset.sum_attach (Nat.divisors 8 ×ˢ Nat.divisors (3 ^ b))
      (fun x : ℕ × ℕ => (1 : ℚ) / (((x.1 * x.2 : ℕ) : ℚ) + 1))
  have h8 : Nat.divisors 8 = {1, 2, 4, 8} := by decide
  rw [e, Finset.sum_product_right, h8, Nat.divisors_prime_pow Nat.prime_three, Finset.sum_map]
  simp only [Finset.sum_insert (show (1 : ℕ) ∉ ({2, 4, 8} : Finset ℕ) by decide),
    Finset.sum_insert (show (2 : ℕ) ∉ ({4, 8} : Finset ℕ) by decide),
    Finset.sum_pair (show (4 : ℕ) ≠ 8 by decide),
    Function.Embedding.coeFn_mk, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, one_mul,
    Nat.cast_ofNat, ← add_assoc]
  have hsub : ∑ j ∈ Finset.range (b + 1),
      ((1 : ℚ) / ((3 : ℚ) ^ j + 1) + 1 / (2 * (3 : ℚ) ^ j + 1) + 1 / (4 * (3 : ℚ) ^ j + 1)
        + 1 / (8 * (3 : ℚ) ^ j + 1)) ≤
      ∑ j ∈ Finset.range (b + 3),
      ((1 : ℚ) / ((3 : ℚ) ^ j + 1) + 1 / (2 * (3 : ℚ) ^ j + 1) + 1 / (4 * (3 : ℚ) ^ j + 1)
        + 1 / (8 * (3 : ℚ) ^ j + 1)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    · intro j _ _
      positivity
  have h := eight_closed b
  have hpos : (0 : ℚ) < (15 / 16) / (3 : ℚ) ^ (b + 2) := by positivity
  have hR : (1 / 2 + 1 / 3 + 1 / 5 + 1 / 9 : ℚ) + (1 / 4 + 1 / 7 + 1 / 13 + 1 / 25)
        + (1 / 10 + 1 / 19 + 1 / 37 + 1 / 73) + 5 / 48 < 2 := by norm_num
  linarith

theorem sum_6 : 1 < ∑ d ∈ (6 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hsub : ({1, 2, 3, 6} : Finset ℕ) ⊆ (6 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl <;> norm_num
  calc (1 : ℚ) < ∑ d ∈ ({1, 2, 3, 6} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

theorem sum_576 : 2 < ∑ d ∈ (576 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hsub : ({1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 32, 36, 48, 64, 72, 96, 144, 192, 288, 576} : Finset ℕ) ⊆ (576 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc (2 : ℚ) < ∑ d ∈ ({1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 32, 36, 48, 64, 72, 96, 144, 192, 288, 576} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

theorem sum_432 : 2 < ∑ d ∈ (432 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hsub : ({1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 36, 48, 54, 72, 108, 144, 216, 432} : Finset ℕ) ⊆ (432 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc (2 : ℚ) < ∑ d ∈ ({1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 36, 48, 54, 72, 108, 144, 216, 432} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

theorem sum_288 : ∑ d ∈ (288 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 2 := by
  rw [show (288 : ℕ).divisors = {1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 32, 36, 48, 72, 96, 144, 288} by decide +kernel]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

/-- `n = 2 ^ a * 3 ^ b` with `a, b ≥ 1`. -/
theorem not_int_of_two_pow_mul_three_pow (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℤ) :
    ∑ d ∈ (2 ^ a * 3 ^ b : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  have hn : (2 ^ a * 3 ^ b : ℕ) ≠ 0 := by positivity
  have h6 : 6 ∣ (2 ^ a * 3 ^ b : ℕ) := by
    have : (6 : ℕ) = 2 ^ 1 * 3 ^ 1 := by norm_num
    rw [this]; exact Nat.mul_dvd_mul (pow_dvd_pow 2 ha) (pow_dvd_pow 3 hb)
  have hlow := lt_of_lt_of_le sum_6 (sum_mono_of_dvd 6 _ h6 hn)
  have hsmall : ∑ d ∈ (2 ^ a * 3 ^ b : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 2 →
      ∑ d ∈ (2 ^ a * 3 ^ b : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := fun h2 =>
    not_int_of_between _ 1 (by exact_mod_cast hlow)
      (by rw [show ((1 : ℤ) : ℚ) + 1 = 2 by norm_num]; exact h2) z
  have hbig : ∀ m : ℕ, m ∣ (2 ^ a * 3 ^ b : ℕ) → 2 < ∑ d ∈ m.divisors, (1 : ℚ) / ((d : ℚ) + 1) →
      ∑ d ∈ (2 ^ a * 3 ^ b : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := fun m hm h2 =>
    not_int_of_between _ 2 (by exact_mod_cast lt_of_lt_of_le h2 (sum_mono_of_dvd m _ hm hn))
      (by rw [show ((2 : ℤ) : ℚ) + 1 = 3 by norm_num]
          exact sum_lt_three_of_two_pow_mul_three_pow a b) z
  rcases Nat.lt_or_ge a 4 with ha4 | ha4
  · have hdvd : (2 ^ a * 3 ^ b : ℕ) ∣ 8 * 3 ^ b := by
      have : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [this]; exact Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega)) (dvd_refl _)
    exact hsmall (lt_of_le_of_lt (sum_mono_of_dvd _ _ hdvd (by positivity))
      (sum_lt_two_of_eight_mul_three_pow b))
  · rcases Nat.lt_or_ge b 2 with hb2 | hb2
    · obtain rfl : b = 1 := by omega
      have h := sum_lt_two_of_three_mul_two_pow a
      rw [Nat.mul_comm] at h
      rw [pow_one]; rw [pow_one] at hsmall
      exact hsmall h
    · rcases Nat.lt_or_ge b 3 with hb3 | hb3
      · obtain rfl : b = 2 := by omega
        rcases Nat.lt_or_ge a 6 with ha6 | ha6
        · have hdvd : (2 ^ a * 3 ^ 2 : ℕ) ∣ 288 := by
            have : (288 : ℕ) = 2 ^ 5 * 3 ^ 2 := by norm_num
            rw [this]; exact Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega)) (dvd_refl _)
          exact hsmall (lt_of_le_of_lt (sum_mono_of_dvd _ _ hdvd (by norm_num)) sum_288)
        · exact hbig 576 (by
            have : (576 : ℕ) = 2 ^ 6 * 3 ^ 2 := by norm_num
            rw [this]; exact Nat.mul_dvd_mul (pow_dvd_pow 2 ha6) (dvd_refl _)) sum_576
      · exact hbig 432 (by
          have : (432 : ℕ) = 2 ^ 4 * 3 ^ 3 := by norm_num
          rw [this]; exact Nat.mul_dvd_mul (pow_dvd_pow 2 ha4) (pow_dvd_pow 3 hb3)) sum_432

/-- Every `n` with exactly two distinct prime factors: `n = p ^ a * q ^ b` with primes `p < q` and
`a, b ≥ 1`. The sum of `1 / (d + 1)` over the divisors of `n` is not an integer. -/
theorem not_int_of_two_prime_pows (a b p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℤ) :
    ∑ d ∈ (p ^ a * q ^ b : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  rcases Nat.lt_or_ge p 3 with hp3 | hp3
  · obtain rfl : p = 2 := by have := hp.two_le; omega
    rcases Nat.lt_or_ge q 5 with hq5 | hq5
    · have hq3 : q = 3 := by
        interval_cases q
        · rfl
        · exact absurd hq (by decide)
      subst hq3
      exact not_int_of_two_pow_mul_three_pow a b ha hb z
    · exact not_int_of_two_pow_mul_prime_pow a b q hq hq5 ha hb z
  · exact not_int_of_odd_two_prime_pows a b p q hp hq hp3 hpq ha hb z

open scoped Pointwise

theorem divisors_two_mul_prime_mul_prime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (2 * p * q).divisors = ({1, 2} : Finset ℕ) * ({1, p} : Finset ℕ) * ({1, q} : Finset ℕ) := by
  rw [Nat.divisors_mul, Nat.divisors_mul, Nat.Prime.divisors Nat.prime_two, hp.divisors,
    hq.divisors]

/-- Upper bound for `n = 2 * p * q` by the eight candidate divisors. -/
theorem sum_two_mul_prime_mul_prime_le (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    ∑ d ∈ (2 * p * q).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≤
      1 / 2 + 1 / 3 + 1 / ((p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / ((q : ℚ) + 1) +
        1 / (2 * (q : ℚ) + 1) + 1 / ((p : ℚ) * q + 1) + 1 / (2 * (p : ℚ) * q + 1) := by
  have h1p : (1 : ℕ) ≠ p := hp.one_lt.ne
  have h1q : (1 : ℕ) ≠ q := hq.one_lt.ne
  rw [divisors_two_mul_prime_mul_prime p q hp hq, Finset.mul_def, Finset.mul_def]
  refine le_trans (Finset.sum_image_le_of_nonneg (fun u _ => by positivity)) ?_
  rw [Finset.sum_product]
  refine le_trans (Finset.sum_image_le_of_nonneg
    (fun u _ => Finset.sum_nonneg (fun _ _ => by positivity))) ?_
  rw [Finset.sum_product]
  simp only [Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2), Finset.sum_pair h1p, Finset.sum_pair h1q]
  push_cast
  apply le_of_eq
  ring

/-- `n = 2 * p * q` with primes `17 ≤ p < q`: the sum is below `1`. -/
theorem sum_lt_one_of_two_mul_prime_mul_prime (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h17 : 17 ≤ p) (hpq : p < q) :
    ∑ d ∈ (2 * p * q).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 1 := by
  have hq19 : 19 ≤ q := by
    rcases Nat.lt_or_ge q 19 with h | h
    · have : q = 18 := by omega
      subst this; exact absurd hq (by decide)
    · exact h
  have hP : (17 : ℚ) ≤ p := by exact_mod_cast h17
  have hQ : (19 : ℚ) ≤ q := by exact_mod_cast hq19
  have hPQ : (323 : ℚ) ≤ (p : ℚ) * q := by nlinarith
  have b1 : 1 / ((p : ℚ) + 1) ≤ 1 / 18 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have b2 : 1 / (2 * (p : ℚ) + 1) ≤ 1 / 35 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have b3 : 1 / ((q : ℚ) + 1) ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have b4 : 1 / (2 * (q : ℚ) + 1) ≤ 1 / 39 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have b5 : 1 / ((p : ℚ) * q + 1) ≤ 1 / 324 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have b6 : 1 / (2 * (p : ℚ) * q + 1) ≤ 1 / 647 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h := sum_two_mul_prime_mul_prime_le p q hp hq
  have e : (1 : ℚ) / 2 + 1 / 3 + 1 / 18 + 1 / 35 + 1 / 20 + 1 / 39 + 1 / 324 + 1 / 647 < 1 := by
    norm_num
  linarith

theorem sum_286 : 1 < ∑ d ∈ (286 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hsub : ({1, 2, 11, 13, 22, 26, 143, 286} : Finset ℕ) ⊆ (286 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc (1 : ℚ) < ∑ d ∈ ({1, 2, 11, 13, 22, 26, 143, 286} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

theorem sum_374 : 1 < ∑ d ∈ (374 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hsub : ({1, 2, 11, 17, 22, 34, 187, 374} : Finset ℕ) ⊆ (374 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc (1 : ℚ) < ∑ d ∈ ({1, 2, 11, 17, 22, 34, 187, 374} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

theorem sum_418 : 1 < ∑ d ∈ (418 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hsub : ({1, 2, 11, 19, 22, 38, 209, 418} : Finset ℕ) ⊆ (418 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc (1 : ℚ) < ∑ d ∈ ({1, 2, 11, 19, 22, 38, 209, 418} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

theorem sum_506 : 1 < ∑ d ∈ (506 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hsub : ({1, 2, 11, 22, 23, 46, 253, 506} : Finset ℕ) ⊆ (506 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc (1 : ℚ) < ∑ d ∈ ({1, 2, 11, 22, 23, 46, 253, 506} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

theorem sum_638 : 1 < ∑ d ∈ (638 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hsub : ({1, 2, 11, 22, 29, 58, 319, 638} : Finset ℕ) ⊆ (638 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc (1 : ℚ) < ∑ d ∈ ({1, 2, 11, 22, 29, 58, 319, 638} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

theorem sum_682 : 1 < ∑ d ∈ (682 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hsub : ({1, 2, 11, 22, 31, 62, 341, 682} : Finset ℕ) ⊆ (682 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc (1 : ℚ) < ∑ d ∈ ({1, 2, 11, 22, 31, 62, 341, 682} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

theorem sum_814 : 1 < ∑ d ∈ (814 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hsub : ({1, 2, 11, 22, 37, 74, 407, 814} : Finset ℕ) ⊆ (814 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc (1 : ℚ) < ∑ d ∈ ({1, 2, 11, 22, 37, 74, 407, 814} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

theorem sum_442 : 1 < ∑ d ∈ (442 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hsub : ({1, 2, 13, 17, 26, 34, 221, 442} : Finset ℕ) ⊆ (442 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc (1 : ℚ) < ∑ d ∈ ({1, 2, 13, 17, 26, 34, 221, 442} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

theorem sum_494 : 1 < ∑ d ∈ (494 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hsub : ({1, 2, 13, 19, 26, 38, 247, 494} : Finset ℕ) ⊆ (494 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc (1 : ℚ) < ∑ d ∈ ({1, 2, 13, 19, 26, 38, 247, 494} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

theorem sum_598 : 1 < ∑ d ∈ (598 : ℕ).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hsub : ({1, 2, 13, 23, 26, 46, 299, 598} : Finset ℕ) ⊆ (598 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc (1 : ℚ) < ∑ d ∈ ({1, 2, 13, 23, 26, 46, 299, 598} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

/-- For `p ∈ {3, 5, 7}` the divisors `1, 2, p, 2p` push the sum above `1`. -/
theorem one_lt_sum_of_two_mul_small_mul (p q : ℕ) (hp : p = 3 ∨ p = 5 ∨ p = 7) (hq : 0 < q) :
    1 < ∑ d ∈ (2 * p * q).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
  have hppos : 0 < p := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hn : 2 * p * q ≠ 0 := by positivity
  have hsub : ({1, 2, p, 2 * p} : Finset ℕ) ⊆ (2 * p * q).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, hn⟩
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact ⟨p * q, by ring⟩
    · exact ⟨2 * q, by ring⟩
    · exact ⟨q, rfl⟩
  calc (1 : ℚ) < ∑ d ∈ ({1, 2, p, 2 * p} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
        rcases hp with rfl | rfl | rfl <;>
        · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton]
          norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)

/-- Squarefree `n = 2 * p * q` with odd primes `p < q`: the sum is not an integer. -/
theorem not_int_of_two_mul_prime_mul_prime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h3 : 3 ≤ p)
    (hpq : p < q) (z : ℤ) :
    ∑ d ∈ (2 * p * q).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  have hle := sum_two_mul_prime_mul_prime_le p q hp hq
  have hn : 0 < 2 * p * q := by have := hp.pos; have := hq.pos; positivity
  have hP : (3 : ℚ) ≤ p := by exact_mod_cast h3
  have hQ : (4 : ℚ) ≤ q := by exact_mod_cast (by omega : 4 ≤ q)
  have hlt2 : ∑ d ∈ (2 * p * q).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 2 := by
    have b1 : 1 / ((p : ℚ) + 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have b2 : 1 / (2 * (p : ℚ) + 1) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have b3 : 1 / ((q : ℚ) + 1) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have b4 : 1 / (2 * (q : ℚ) + 1) ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have b5 : 1 / ((p : ℚ) * q + 1) ≤ 1 / 13 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have b6 : 1 / (2 * (p : ℚ) * q + 1) ≤ 1 / 25 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have e : (1 : ℚ) / 2 + 1 / 3 + 1 / 4 + 1 / 7 + 1 / 5 + 1 / 9 + 1 / 13 + 1 / 25 < 2 := by
      norm_num
    linarith
  have hgt : ∀ m : ℕ, 1 < ∑ d ∈ m.divisors, (1 : ℚ) / ((d : ℚ) + 1) → m = 2 * p * q →
      ∑ d ∈ (2 * p * q).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := fun m h1 hm =>
    not_int_of_between _ 1 (by rw [← hm]; exact_mod_cast h1)
      (by rw [show ((1 : ℤ) : ℚ) + 1 = 2 by norm_num]; exact hlt2) z
  have hsmall : ∀ A B C D E F : ℚ, (p : ℚ) + 1 ≥ A → 2 * (p : ℚ) + 1 ≥ B → (q : ℚ) + 1 ≥ C →
      2 * (q : ℚ) + 1 ≥ D → (p : ℚ) * q + 1 ≥ E → 2 * (p : ℚ) * q + 1 ≥ F →
      0 < A → 0 < B → 0 < C → 0 < D → 0 < E → 0 < F →
      1 / 2 + 1 / 3 + 1 / A + 1 / B + 1 / C + 1 / D + 1 / E + 1 / F < 1 →
      ∑ d ∈ (2 * p * q).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
    intro A B C D E F hA hB hC hD hE hF pA pB pC pD pE pF hsum
    have b1 := one_div_le_one_div_of_le pA hA
    have b2 := one_div_le_one_div_of_le pB hB
    have b3 := one_div_le_one_div_of_le pC hC
    have b4 := one_div_le_one_div_of_le pD hD
    have b5 := one_div_le_one_div_of_le pE hE
    have b6 := one_div_le_one_div_of_le pF hF
    exact not_int_of_lt_one _ hn (by linarith) z
  rcases Nat.lt_or_ge p 17 with hp17 | hp17
  · have hcases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
      interval_cases p <;> first | omega | exact absurd hp (by decide)
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact hgt _ (one_lt_sum_of_two_mul_small_mul 3 q (Or.inl rfl) hq.pos) rfl
    · exact hgt _ (one_lt_sum_of_two_mul_small_mul 5 q (Or.inr (Or.inl rfl)) hq.pos) rfl
    · exact hgt _ (one_lt_sum_of_two_mul_small_mul 7 q (Or.inr (Or.inr rfl)) hq.pos) rfl
    · rcases Nat.lt_or_ge q 41 with hq41 | hq41
      · interval_cases q
        all_goals first
        | exact hgt _ sum_286 rfl
        | exact hgt _ sum_374 rfl
        | exact hgt _ sum_418 rfl
        | exact hgt _ sum_506 rfl
        | exact hgt _ sum_638 rfl
        | exact hgt _ sum_682 rfl
        | exact hgt _ sum_814 rfl
          | exact absurd hq (by decide)
      · have hQ' : (41 : ℚ) ≤ q := by exact_mod_cast hq41
        exact hsmall 12 23 42 83 452 903 (by norm_num) (by norm_num) (by linarith) (by linarith)
          (by push_cast; nlinarith) (by push_cast; nlinarith) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rcases Nat.lt_or_ge q 29 with hq29 | hq29
      · interval_cases q
        all_goals first
        | exact hgt _ sum_442 rfl
        | exact hgt _ sum_494 rfl
        | exact hgt _ sum_598 rfl
          | exact absurd hq (by decide)
      · have hQ' : (29 : ℚ) ≤ q := by exact_mod_cast hq29
        exact hsmall 14 27 30 59 378 755 (by norm_num) (by norm_num) (by linarith) (by linarith)
          (by push_cast; nlinarith) (by push_cast; nlinarith) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_int_of_lt_one _ hn (sum_lt_one_of_two_mul_prime_mul_prime p q hp hq hp17 hpq) z

/-- `n = 4 * p * q` with odd primes `p < q`: the sum is strictly between `1` and `2`. -/
theorem not_int_of_four_mul_prime_mul_prime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h3 : 3 ≤ p)
    (hpq : p < q) (z : ℤ) :
    ∑ d ∈ (4 * p * q).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  have hppos := hp.pos
  have hqpos := hq.pos
  have hn : 4 * p * q ≠ 0 := by positivity
  have h1p : (1 : ℕ) ≠ p := hp.one_lt.ne
  have h1q : (1 : ℕ) ≠ q := hq.one_lt.ne
  have hP : (3 : ℚ) ≤ p := by exact_mod_cast h3
  have hq5 : 5 ≤ q := by
    rcases Nat.lt_or_ge q 5 with h | h
    · have : q = 4 := by omega
      subst this; exact absurd hq (by decide)
    · exact h
  have hQ : (5 : ℚ) ≤ q := by exact_mod_cast hq5
  have hlow : 1 < ∑ d ∈ (4 * p * q).divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
    have hsub : ({1, 2, 4} : Finset ℕ) ⊆ (4 * p * q).divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_divisors]
      refine ⟨?_, hn⟩
      rcases hd with rfl | rfl | rfl
      · exact one_dvd _
      · exact ⟨2 * p * q, by ring⟩
      · exact ⟨p * q, by ring⟩
    calc (1 : ℚ) < ∑ d ∈ ({1, 2, 4} : Finset ℕ), (1 : ℚ) / ((d : ℚ) + 1) := by
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          norm_num
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
  have hup : ∑ d ∈ (4 * p * q).divisors, (1 : ℚ) / ((d : ℚ) + 1) < 2 := by
    rw [Nat.divisors_mul, Nat.divisors_mul, show (4 : ℕ).divisors = {1, 2, 4} by decide,
      hp.divisors, hq.divisors, Finset.mul_def, Finset.mul_def]
    refine lt_of_le_of_lt (Finset.sum_image_le_of_nonneg (fun u _ => by positivity)) ?_
    rw [Finset.sum_product]
    refine lt_of_le_of_lt (Finset.sum_image_le_of_nonneg
      (fun u _ => Finset.sum_nonneg (fun _ _ => by positivity))) ?_
    rw [Finset.sum_product]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
      Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 4), Finset.sum_pair h1p, Finset.sum_pair h1q]
    push_cast
    have c1 : 1 / ((p : ℚ) + 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have c2 : 1 / (2 * (p : ℚ) + 1) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have c3 : 1 / (4 * (p : ℚ) + 1) ≤ 1 / 13 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have c4 : 1 / ((q : ℚ) + 1) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have c5 : 1 / (2 * (q : ℚ) + 1) ≤ 1 / 11 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have c6 : 1 / (4 * (q : ℚ) + 1) ≤ 1 / 21 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have c7 : 1 / ((p : ℚ) * q + 1) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have c8 : 1 / (2 * (p : ℚ) * q + 1) ≤ 1 / 31 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have c9 : 1 / (4 * (p : ℚ) * q + 1) ≤ 1 / 61 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    norm_num
    simp only [one_div] at c1 c2 c3 c4 c5 c6 c7 c8 c9
    linarith
  exact not_int_of_between _ 1 (by exact_mod_cast hlow)
    (by rw [show ((1 : ℤ) : ℚ) + 1 = 2 by norm_num]; exact hup) z


/-- A positive `n` is the product of its prime powers over its prime factors. -/
theorem prod_primeFactors_pow (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

end OMA.MO315770

namespace OMA.R_mo_315770_R1_H2_R1

open OMA.MO315770

/-- The family `n = 2 p q r` with odd primes `p < q < r`. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → 2 < p → p < q → q < r →
    ∀ z : ℤ, ∑ d ∈ (2 * p * q * r).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z

/-- The remaining hard case. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 3 ≤ n.primeFactors.card →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 2 * p * q) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 4 * p * q) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ n = 2 * p * q * r) →
    (¬ ∃ k q e : ℕ, k ∣ n ∧ q.Prime ∧ 0 < e ∧ q ^ e ∣ n / k + 1 ∧ k ≤ q ^ e ∧
      n < (q ^ e + k) * (q ^ e - 1)) →
    ∀ z : ℤ, ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z


theorem main : H1 → H2 → OMA.R_mo_315770_R1.H2 := by
  intro h1 h2 n hn hpp z
  have hn0 : n ≠ 0 := hn.ne'
  have hprod := prod_primeFactors_pow n hn0
  have hexp : ∀ p ∈ n.primeFactors, p.Prime ∧ 1 ≤ n.factorization p := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    exact ⟨hp'.1, (hp'.1.dvd_iff_one_le_factorization hn0).mp hp'.2.1⟩
  rcases Nat.lt_or_ge n.primeFactors.card 3 with hc | hc
  · interval_cases hcard : n.primeFactors.card
    · rw [Finset.card_eq_zero] at hcard
      rw [hcard, Finset.prod_empty] at hprod
      exact absurd (by rw [← hprod]; simp) (hpp 2 0 Nat.prime_two)
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
      have hpm : p ∈ n.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
      rw [hp, Finset.prod_singleton] at hprod
      exact absurd hprod.symm (hpp p _ (hexp p hpm).1)
    · obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp hcard
      have hx := hexp x (by rw [hs]; simp)
      have hy := hexp y (by rw [hs]; simp)
      rw [hs, Finset.prod_pair hxy] at hprod
      rcases Nat.lt_or_gt_of_ne hxy with h | h
      · rw [← hprod]
        exact not_int_of_two_prime_pows _ _ x y hx.1 hy.1 h hx.2 hy.2 z
      · rw [← hprod, Nat.mul_comm]
        exact not_int_of_two_prime_pows _ _ y x hy.1 hx.1 h hy.2 hx.2 z
  · by_cases hA : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 2 * p * q
    · obtain ⟨p, q, hp, hq, h3, hpq, rfl⟩ := hA
      exact not_int_of_two_mul_prime_mul_prime p q hp hq h3 hpq z
    by_cases hB : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 4 * p * q
    · obtain ⟨p, q, hp, hq, h3, hpq, rfl⟩ := hB
      exact not_int_of_four_mul_prime_mul_prime p q hp hq h3 hpq z
    by_cases hC : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧
        n = 2 * p * q * r
    · obtain ⟨p, q, r, hp, hq, hr, h2p, hpq, hqr, rfl⟩ := hC
      exact h1 p q r hp hq hr h2p hpq hqr z
    by_cases hD : ∃ k q e : ℕ, k ∣ n ∧ q.Prime ∧ 0 < e ∧ q ^ e ∣ n / k + 1 ∧ k ≤ q ^ e ∧
        n < (q ^ e + k) * (q ^ e - 1)
    · obtain ⟨k, q, e, hk, hq, he, hdvd, hkQ, hbig⟩ := hD
      exact not_int_of_large_prime_pow_cofactor n k q e hn hk hq he hdvd hkQ hbig z
    exact h2 n hn hc hA hB hC hD z

end OMA.R_mo_315770_R1_H2_R1
