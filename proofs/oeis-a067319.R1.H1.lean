import OMAReductions.R_oeis_a067319_R1

/-!
Step oeis-a067319.R1.H1 (Dean Hickerson's 2002 argument, OEIS A067319): granting that
no Fermat number `2^(2^k)+1` is prime beyond `k ≤ 4`, the only `n` with `phi(n)^phi(n)+1`
prime are the nine listed numbers.

Let `m = phi(n)` and suppose `m^m+1` is prime.
* If `m = u * 2^e` with odd `u ≥ 3`, then `m^m+1 = (m^(2^e))^u + 1` and `m^(2^e)+1`
  is a proper divisor (odd-exponent factorization `Odd.nat_add_dvd_pow_add_pow`): composite.
* Else `m = 2^e`. If `e = v * 2^k` with odd `v ≥ 3`, then `m^m+1 = 2^(v * 2^(k+e))+1`
  and `2^(2^(k+e))+1` is a proper divisor: composite.
* Else `e = 2^k`, so `m^m+1 = F_(k+2^k)`; `m ∉ {1,2,4}` forces `k ≥ 2`, hence
  `k+2^k ≥ 6 > 4` and the Fermat hypothesis says `F_(k+2^k)` is not prime.
So `m ∈ {1,2,4}`. Then `phi(n)=1` gives `n ∈ {1,2}`; `phi(n)=2` gives `n ∣ 12`, hence
`n ∈ {3,4,6}`; `phi(n)=4` gives `n ∣ 120`, hence `n ∈ {5,8,10,12}` (Euler product
formula bounds the factorization support and exponents; the divisor lists are decided).
-- hermes-sentinel, 2026-12-05
-/

open Nat

namespace OMA.A067319Aux

lemma exists_odd_mul_pow_two : ∀ m : ℕ, 1 ≤ m → ∃ u e : ℕ, m = u * 2 ^ e ∧ Odd u := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h : m % 2 = 0
    · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
      have ht1 : 1 ≤ t := by omega
      have htm : t < m := by omega
      obtain ⟨u, e, hu, huodd⟩ := ih t htm ht1
      exact ⟨u, e + 1, by rw [ht, hu, pow_succ]; ring, huodd⟩
    · exact ⟨m, 0, by omega, ⟨(m - 1) / 2, by omega⟩⟩

lemma not_prime_of_dvd_lt {N d : ℕ} (hd : d ∣ N) (h1 : 1 < d) (h2 : d < N) : ¬ N.Prime := by
  intro hpr
  have := hpr.eq_one_or_self_of_dvd d hd
  omega

-- factorization constants (kernel-decide gets stuck in padicValNat; go algebraically)

lemma fac12_2 : (12 : ℕ).factorization 2 = 2 := by
  have h : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
  have h1 : (2 ^ 2 : ℕ).factorization 2 = 2 := Nat.factorization_pow_self Nat.prime_two
  have h2 : (3 : ℕ).factorization 2 = 0 := by rw [Nat.factorization_eq_zero_iff]; decide
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply, h1, h2]

lemma fac12_3 : (12 : ℕ).factorization 3 = 1 := by
  have h : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
  have h1 : (2 ^ 2 : ℕ).factorization 3 = 0 := by rw [Nat.factorization_eq_zero_iff]; decide
  have h2 : (3 : ℕ).factorization 3 = 1 := by
    simpa using Nat.factorization_pow_self Nat.prime_three (n := 1)
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply, h1, h2]

lemma fac120_2 : (120 : ℕ).factorization 2 = 3 := by
  have h : (120 : ℕ) = 2 ^ 3 * 3 * 5 := by norm_num
  have h1 : (2 ^ 3 : ℕ).factorization 2 = 3 := Nat.factorization_pow_self Nat.prime_two
  have h2 : (3 : ℕ).factorization 2 = 0 := by rw [Nat.factorization_eq_zero_iff]; decide
  have h3 : (5 : ℕ).factorization 2 = 0 := by rw [Nat.factorization_eq_zero_iff]; decide
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, Finsupp.add_apply, h1, h2, h3]

lemma fac120_3 : (120 : ℕ).factorization 3 = 1 := by
  have h : (120 : ℕ) = 2 ^ 3 * 3 * 5 := by norm_num
  have h1 : (2 ^ 3 : ℕ).factorization 3 = 0 := by rw [Nat.factorization_eq_zero_iff]; decide
  have h2 : (3 : ℕ).factorization 3 = 1 := by
    simpa using Nat.factorization_pow_self Nat.prime_three (n := 1)
  have h3 : (5 : ℕ).factorization 3 = 0 := by rw [Nat.factorization_eq_zero_iff]; decide
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, Finsupp.add_apply, h1, h2, h3]

lemma fac120_5 : (120 : ℕ).factorization 5 = 1 := by
  have h : (120 : ℕ) = 2 ^ 3 * 3 * 5 := by norm_num
  have h1 : (2 ^ 3 : ℕ).factorization 5 = 0 := by rw [Nat.factorization_eq_zero_iff]; decide
  have h2 : (3 : ℕ).factorization 5 = 0 := by rw [Nat.factorization_eq_zero_iff]; decide
  have h3 : (5 : ℕ).factorization 5 = 1 := by
    simpa using Nat.factorization_pow_self Nat.prime_five (n := 1)
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, Finsupp.add_apply, h1, h2, h3]

/-- `phi n = 2` pins `n` to `{3,4,6}`: every Euler factor divides 2, so `p - 1 ∈ {1,2}`
for every support prime, giving exponent bounds `k2 ≤ 2`, `k3 ≤ 1`, i.e. `n ∣ 12`. -/
lemma totient_eq_two_cases {n : ℕ} (h : n.totient = 2) : n = 3 ∨ n = 4 ∨ n = 6 := by
  have hn0 : n ≠ 0 := by
    intro z; subst z; rw [Nat.totient_zero] at h; norm_num at h
  have hE : ∏ p ∈ n.factorization.support, p ^ (n.factorization p - 1) * (p - 1) = 2 := by
    have h1 := Nat.totient_eq_prod_factorization hn0
    rw [h] at h1
    exact h1.symm
  have hsupp : ∀ p ∈ n.factorization.support, p = 2 ∨ p = 3 := by
    intro p hp
    have hfd : p ^ (n.factorization p - 1) * (p - 1) ∣ 2 := by
      have := Finset.dvd_prod_of_mem (fun z => z ^ (n.factorization z - 1) * (z - 1)) hp
      rw [hE] at this
      exact this
    have hd1 : p - 1 ∣ 2 :=
      dvd_trans (dvd_mul_left (p - 1) (p ^ (n.factorization p - 1))) hfd
    set q := p - 1 with hqdef
    have hq : q ∣ 2 := hd1
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hq
    interval_cases q
    · exact absurd hq (by decide)
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hle : n.factorization ≤ (12 : ℕ).factorization := by
    intro p
    by_cases hp : p ∈ n.factorization.support
    · have hs := hsupp p hp
      rcases hs with rfl | rfl
      · -- p = 2 in support: 2^(k-1)·1 ∣ 2 forces k ≤ 2
        have hfd : 2 ^ (n.factorization 2 - 1) * (2 - 1) ∣ 2 := by
          have := Finset.dvd_prod_of_mem (fun z => z ^ (n.factorization z - 1) * (z - 1)) hp
          rw [hE] at this
          exact this
        have hle2 : 2 ^ (n.factorization 2 - 1) * (2 - 1) ≤ 2 := Nat.le_of_dvd (by decide) hfd
        have hc := fac12_2
        have hb : n.factorization 2 ≤ 2 := by
          by_contra hbig; push_neg at hbig
          have h4 : 4 ≤ 2 ^ (n.factorization 2 - 1) :=
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (n.factorization 2 - 1) := pow_le_pow_right' (by decide) (by omega)
          nlinarith
        omega
      · -- p = 3 in support: 3^(k-1)·2 ∣ 2 forces k ≤ 1
        have hfd : 3 ^ (n.factorization 3 - 1) * (3 - 1) ∣ 2 := by
          have := Finset.dvd_prod_of_mem (fun z => z ^ (n.factorization z - 1) * (z - 1)) hp
          rw [hE] at this
          exact this
        have hle3 : 3 ^ (n.factorization 3 - 1) * (3 - 1) ≤ 2 := Nat.le_of_dvd (by decide) hfd
        have hc := fac12_3
        have hb : n.factorization 3 ≤ 1 := by
          by_contra hbig; push_neg at hbig
          have h3 : 3 ≤ 3 ^ (n.factorization 3 - 1) :=
            calc 3 = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ (n.factorization 3 - 1) := pow_le_pow_right' (by decide) (by omega)
          nlinarith
        omega
    · have hz : n.factorization p = 0 := by
        by_contra hz
        exact hp (Finsupp.mem_support_iff.mpr hz)
      omega
  have hdvd : n ∣ 12 := (Nat.factorization_le_iff_dvd hn0 (by decide)).mp hle
  have hmem : n ∈ Nat.divisors 12 := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
  have hfin : ∀ d ∈ Nat.divisors 12, d.totient = 2 → d = 3 ∨ d = 4 ∨ d = 6 := by decide
  exact hfin n hmem h

/-- `phi n = 4` pins `n` to `{5,8,10,12}`: support `{2,3,5}`, exponent bounds 3, 1, 1,
i.e. `n ∣ 120`. -/
lemma totient_eq_four_cases {n : ℕ} (h : n.totient = 4) : n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by
  have hn0 : n ≠ 0 := by
    intro z; subst z; rw [Nat.totient_zero] at h; norm_num at h
  have hE : ∏ p ∈ n.factorization.support, p ^ (n.factorization p - 1) * (p - 1) = 4 := by
    have h1 := Nat.totient_eq_prod_factorization hn0
    rw [h] at h1
    exact h1.symm
  have hsupp : ∀ p ∈ n.factorization.support, p = 2 ∨ p = 3 ∨ p = 5 := by
    intro p hp
    have hfd : p ^ (n.factorization p - 1) * (p - 1) ∣ 4 := by
      have := Finset.dvd_prod_of_mem (fun z => z ^ (n.factorization z - 1) * (z - 1)) hp
      rw [hE] at this
      exact this
    have hd1 : p - 1 ∣ 4 :=
      dvd_trans (dvd_mul_left (p - 1) (p ^ (n.factorization p - 1))) hfd
    set q := p - 1 with hqdef
    have hq : q ∣ 4 := hd1
    have hle : q ≤ 4 := Nat.le_of_dvd (by decide) hq
    interval_cases q
    · exact absurd hq (by decide)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact absurd hq (by decide)
    · exact Or.inr (Or.inr (by omega))
  have hle : n.factorization ≤ (120 : ℕ).factorization := by
    intro p
    by_cases hp : p ∈ n.factorization.support
    · have hs := hsupp p hp
      rcases hs with rfl | rfl | rfl
      · -- p = 2: 2^(k-1) ∣ 4 forces k ≤ 3
        have hfd : 2 ^ (n.factorization 2 - 1) * (2 - 1) ∣ 4 := by
          have := Finset.dvd_prod_of_mem (fun z => z ^ (n.factorization z - 1) * (z - 1)) hp
          rw [hE] at this
          exact this
        have hle2 : 2 ^ (n.factorization 2 - 1) * (2 - 1) ≤ 4 := Nat.le_of_dvd (by decide) hfd
        have hc := fac120_2
        have hb : n.factorization 2 ≤ 3 := by
          by_contra hbig; push_neg at hbig
          have h8 : 8 ≤ 2 ^ (n.factorization 2 - 1) :=
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ (n.factorization 2 - 1) := pow_le_pow_right' (by decide) (by omega)
          nlinarith
        omega
      · -- p = 3: 3^(k-1)·2 ∣ 4 forces k ≤ 1
        have hfd : 3 ^ (n.factorization 3 - 1) * (3 - 1) ∣ 4 := by
          have := Finset.dvd_prod_of_mem (fun z => z ^ (n.factorization z - 1) * (z - 1)) hp
          rw [hE] at this
          exact this
        have hle3 : 3 ^ (n.factorization 3 - 1) * (3 - 1) ≤ 4 := Nat.le_of_dvd (by decide) hfd
        have hc := fac120_3
        have hb : n.factorization 3 ≤ 1 := by
          by_contra hbig; push_neg at hbig
          have h3 : 3 ≤ 3 ^ (n.factorization 3 - 1) :=
            calc 3 = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ (n.factorization 3 - 1) := pow_le_pow_right' (by decide) (by omega)
          nlinarith
        omega
      · -- p = 5: 5^(k-1)·4 ∣ 4 forces k ≤ 1
        have hfd : 5 ^ (n.factorization 5 - 1) * (5 - 1) ∣ 4 := by
          have := Finset.dvd_prod_of_mem (fun z => z ^ (n.factorization z - 1) * (z - 1)) hp
          rw [hE] at this
          exact this
        have hle5 : 5 ^ (n.factorization 5 - 1) * (5 - 1) ≤ 4 := Nat.le_of_dvd (by decide) hfd
        have hc := fac120_5
        have hb : n.factorization 5 ≤ 1 := by
          by_contra hbig; push_neg at hbig
          have h5 : 5 ≤ 5 ^ (n.factorization 5 - 1) :=
            calc 5 = 5 ^ 1 := by norm_num
              _ ≤ 5 ^ (n.factorization 5 - 1) := pow_le_pow_right' (by decide) (by omega)
          nlinarith
        omega
    · have hz : n.factorization p = 0 := by
        by_contra hz
        exact hp (Finsupp.mem_support_iff.mpr hz)
      omega
  have hdvd : n ∣ 120 := (Nat.factorization_le_iff_dvd hn0 (by decide)).mp hle
  have hmem : n ∈ Nat.divisors 120 := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
  have hfin : ∀ d ∈ Nat.divisors 120, d.totient = 4 → d = 5 ∨ d = 8 ∨ d = 10 ∨ d = 12 := by decide
  exact hfin n hmem h

end OMA.A067319Aux

open OMA.A067319Aux

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a067319_R1.H1 := by
  intro hf n ⟨hn0, hpr⟩
  set m := n.totient with hm_def
  -- Step 1: primality of m^m+1 forces m ∈ {1,2,4}
  have hmtot : 1 ≤ m := by
    have := Nat.totient_pos.mpr hn0
    omega
  have key : m = 1 ∨ m = 2 ∨ m = 4 := by
    by_contra! hnot
    have hm2 : 2 ≤ m := by omega
    obtain ⟨u, e, hu, huodd⟩ := exists_odd_mul_pow_two m (by omega)
    by_cases hu3 : 3 ≤ u
    · -- m = u * 2^e, u odd ≥ 3: m^m+1 = a^u + 1 with a = m^(2^e); a+1 is a proper divisor
      set a := m ^ 2 ^ e with ha_def
      have hau : a ^ u = m ^ m := by
        rw [ha_def, ← pow_mul, mul_comm, ← hu]
      have hdvd : a + 1 ∣ a ^ u + 1 := by
        have := huodd.nat_add_dvd_pow_add_pow (x := a) (y := 1)
        rwa [one_pow] at this
      have ha2 : 2 ≤ a := by
        have h2e : 1 ≤ 2 ^ e := by
          have := pow_pos (by decide : (0 : ℕ) < 2) e; omega
        rw [ha_def]
        calc 2 ≤ m := by omega
          _ = m ^ 1 := by simp
          _ ≤ m ^ (2 ^ e) := pow_le_pow_right' (by omega) h2e
      have hlt : a + 1 < a ^ u + 1 := by
        have h3 : 1 < a ^ (u - 2) := by
          have h12 : a ^ 1 ≤ a ^ (u - 2) := pow_le_pow_right' (by omega) (by omega)
          simp at h12; omega
        calc a + 1 ≤ a ^ 2 := by nlinarith
          _ = a ^ 2 * 1 := by simp
          _ < a ^ 2 * a ^ (u - 2) := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
          _ = a ^ (2 + (u - 2)) := by rw [← pow_add]
          _ = a ^ u := by congr 1; omega
          _ < a ^ u + 1 := by omega
      have hcontra : ¬ (m ^ m + 1).Prime := by
        rw [← hau]
        exact not_prime_of_dvd_lt hdvd (by omega) hlt
      exact absurd hpr hcontra
    · -- u = 1: m = 2^e
      have hu1 : u = 1 := by
        have hub : u ≤ 2 := by omega
        interval_cases u
        · omega  -- u = 0 contradicts 1 ≤ u
        · rfl
        · exfalso; exact absurd huodd (by decide)  -- Odd 2 is false
      subst hu1
      have he1 : 1 ≤ e := by
        by_contra hc; push_neg at hc
        have he0 : e = 0 := by omega
        rw [he0, pow_zero, mul_one] at hu
        omega
      obtain ⟨v, k, hv, hvodd⟩ := exists_odd_mul_pow_two e he1
      have hvpos : 1 ≤ v := by
        by_contra hc; push_neg at hc
        have hv0 : v = 0 := by omega
        rw [hv0, zero_mul] at hv
        omega
      by_cases hv3 : 3 ≤ v
      · -- m^m+1 = 2^(v·2^(k+e))+1 = x^v + 1 with x = 2^(2^(k+e)); x+1 is a proper divisor
        set x := 2 ^ 2 ^ (k + e) with hx_def
        have hexp : e * 2 ^ e = v * 2 ^ (k + e) := by
          rw [hv, mul_assoc, ← pow_add]
        have hmid : m ^ m + 1 = x ^ v + 1 := by
          have hm2e : m = 2 ^ e := by rw [hu]; ring
          calc m ^ m + 1 = (2 ^ e) ^ (2 ^ e) + 1 := by rw [hm2e]
            _ = 2 ^ (e * 2 ^ e) + 1 := by rw [← pow_mul]
            _ = 2 ^ (v * 2 ^ (k + e)) + 1 := by rw [hexp]
            _ = (2 ^ 2 ^ (k + e)) ^ v + 1 := by rw [← pow_mul, mul_comm]
            _ = x ^ v + 1 := by rw [hx_def]
        have hdvd : x + 1 ∣ x ^ v + 1 := by
          have := hvodd.nat_add_dvd_pow_add_pow (x := x) (y := 1)
          rwa [one_pow] at this
        have hx2 : 2 ≤ x := by
          have h2ke : 1 ≤ 2 ^ (k + e) := by
            have := pow_pos (by decide : (0 : ℕ) < 2) (k + e); omega
          rw [hx_def]
          calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ (2 ^ (k + e)) := pow_le_pow_right' (by decide) h2ke
        have hlt : x + 1 < x ^ v + 1 := by
          have h3 : 1 < x ^ (v - 2) := by
            have h12 : x ^ 1 ≤ x ^ (v - 2) := pow_le_pow_right' (by omega) (by omega)
            simp at h12; omega
          calc x + 1 ≤ x ^ 2 := by nlinarith
            _ = x ^ 2 * 1 := by simp
            _ < x ^ 2 * x ^ (v - 2) := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
            _ = x ^ (2 + (v - 2)) := by rw [← pow_add]
            _ = x ^ v := by congr 1; omega
            _ < x ^ v + 1 := by omega
        have hcontra : ¬ (m ^ m + 1).Prime := by
          rw [hmid]
          exact not_prime_of_dvd_lt hdvd (by omega) hlt
        exact absurd hpr hcontra
      · -- v = 1: e = 2^k, m = 2^(2^k), m^m+1 = F_(k+2^k) with k+2^k ≥ 6
        have hv1 : v = 1 := by
          have hvb : v ≤ 2 := by omega
          interval_cases v
          · rfl
          · exfalso; exact absurd hvodd (by decide)  -- Odd 2 is false
        have heq : e = 2 ^ k := by rw [hv1, one_mul] at hv; exact hv
        have hk2 : 2 ≤ k := by
          by_contra hc; push_neg at hc
          have hke : e ≤ 2 := by
            rw [heq]
            calc 2 ^ k ≤ 2 ^ 1 := pow_le_pow_right' (by decide : 1 ≤ 2) (by omega)
              _ = 2 := by norm_num
          interval_cases e
          · have : m = 2 := by rw [hu]; norm_num
            omega
          · have : m = 4 := by rw [hu]; norm_num
            omega
        have hF : m ^ m + 1 = 2 ^ 2 ^ (k + 2 ^ k) + 1 := by
          have hmeq : m = 2 ^ 2 ^ k := by rw [hu, heq]; ring
          calc m ^ m + 1 = (2 ^ 2 ^ k) ^ (2 ^ 2 ^ k) + 1 := by rw [hmeq]
            _ = 2 ^ (2 ^ k * 2 ^ 2 ^ k) + 1 := by rw [← pow_mul]
            _ = 2 ^ (2 ^ (k + 2 ^ k)) + 1 := by rw [← pow_add]
        have hj : 5 ≤ k + 2 ^ k := by
          have h4 : 2 ^ 2 ≤ 2 ^ k := pow_le_pow_right' (by decide) hk2
          omega
        have hnp : ¬ (2 ^ 2 ^ (k + 2 ^ k) + 1).Prime := by
          intro hprime
          have := hf (k + 2 ^ k) hprime
          omega
        rw [← hF] at hnp
        exact absurd hpr hnp
  -- Step 2: m ∈ {1,2,4} classifies n
  rcases key with h1 | h2 | h4
  · rw [hm_def] at h1
    have := Nat.totient_eq_one_iff.mp h1
    rcases this with rfl | rfl <;> simp
  · rw [hm_def] at h2
    have := totient_eq_two_cases h2
    rcases this with rfl | rfl | rfl <;> simp
  · rw [hm_def] at h4
    have := totient_eq_four_cases h4
    rcases this with rfl | rfl | rfl | rfl <;> simp