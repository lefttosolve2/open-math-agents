import OMAStatements.S_oeis_a293715

-- Problem: OEIS A293715 (Shapiro's conjecture: A007755(n) is prime for all n > 1).
-- Fast factored disproof at n = 13: A007755(13) = 2329 = 17 * 137 is composite.
-- Adapted from the merged disproof proofs/oeis-a007755.lean (Credit: @JamesSlash).
-- uses note #492978
-- uses note #518064

namespace OMA.A293715Disproof

open OMA.S_oeis_a293715

private lemma half : ∀ n : ℕ, Nat.totient (2 * n) ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with he | ho
    · rw [Nat.totient_two_mul_of_even he]
      obtain ⟨k, rfl⟩ := he
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp
      · have := ih k (by omega)
        rw [← two_mul] at *; omega
    · rw [Nat.totient_two_mul_of_odd ho]
      exact Nat.totient_le n

private lemma reach : ∀ s v : ℕ, 0 < v → (v = 1 ∨ Even v) → v < 2 ^ (s + 1) →
    (Nat.totient^[s]) v = 1
  | 0, v, h0, _, h => by
    simp only [zero_add, pow_one] at h
    simp only [Function.iterate_zero, id_eq]; omega
  | s + 1, v, h0, hv, h => by
    rw [Function.iterate_succ_apply]
    rcases hv with rfl | ⟨k, rfl⟩
    · rw [Nat.totient_one]
      exact reach s 1 one_pos (Or.inl rfl) (Nat.one_lt_two_pow (by omega))
    · have hk : Nat.totient (k + k) ≤ k := by rw [← two_mul]; exact half k
      have hpos : 0 < Nat.totient (k + k) := Nat.totient_pos.2 h0
      have hlt : Nat.totient (k + k) < 2 ^ (s + 1) := by rw [pow_succ] at h; omega
      apply reach s _ hpos _ hlt
      by_cases h2 : 2 < k + k
      · exact Or.inr (Nat.totient_even h2)
      · left
        have hk1 : k = 1 := by omega
        rw [hk1, show (1 : ℕ) + 1 = 2 by rfl, Nat.totient_two]

private lemma totient_dvd_le {p m : ℕ} (hp : p.Prime) (hd : p ∣ m) :
    Nat.totient m * p ≤ (p - 1) * m := by
  obtain ⟨k, rfl⟩ := hd
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · by_cases hpk : p ∣ k
    · have h1 : Nat.totient (p * k) = p * Nat.totient k := by
        rw [Nat.totient_mul_of_prime_of_dvd hp hpk]
      have h2 := totient_dvd_le hp hpk
      rw [h1]
      nlinarith
    · have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hpk
      rw [Nat.totient_mul hcop, Nat.totient_prime hp]
      have hle : Nat.totient k ≤ k := Nat.totient_le k
      calc (p - 1) * Nat.totient k * p ≤ (p - 1) * k * p := by gcongr
        _ = (p - 1) * (p * k) := by ring
termination_by m
decreasing_by
  have := hp.one_lt
  nlinarith

private lemma reach11_of_totient_lt {m : ℕ} (hm : 2 < m) (hlt : Nat.totient m < 2048) :
    (Nat.totient^[11]) m = 1 := by
  rw [Function.iterate_succ_apply]
  exact reach 10 (Nat.totient m) (Nat.totient_pos.2 (by omega)) (Or.inr (Nat.totient_even hm)) (by norm_num; omega)

private lemma reach11_of_totient2_lt {m : ℕ} (h2 : 2 < Nat.totient m)
    (hlt : Nat.totient (Nat.totient m) < 1024) :
    (Nat.totient^[11]) m = 1 := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  exact reach 9 (Nat.totient (Nat.totient m)) (Nat.totient_pos.2 (by omega))
    (Or.inr (Nat.totient_even h2)) (by norm_num; omega)

private lemma reach11_of_totient3_lt {m : ℕ} (h3 : 2 < Nat.totient (Nat.totient m))
    (hlt : Nat.totient (Nat.totient (Nat.totient m)) < 512) :
    (Nat.totient^[11]) m = 1 := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
  exact reach 8 _ (Nat.totient_pos.2 (by omega))
    (Or.inr (Nat.totient_even h3)) (by norm_num; omega)

private lemma reach11_of_totient4_lt {m : ℕ}
    (h4 : 2 < Nat.totient (Nat.totient (Nat.totient m)))
    (hlt : Nat.totient (Nat.totient (Nat.totient (Nat.totient m))) < 256) :
    (Nat.totient^[11]) m = 1 := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
  exact reach 7 _ (Nat.totient_pos.2 (by omega))
    (Or.inr (Nat.totient_even h4)) (by norm_num; omega)

private lemma mem_rem_fin :
    ∀ a : Fin 14, ∀ b : Fin 20,
      let m := 2049 + 20 * a.val + b.val
      m % 2 = 1 → m % 3 ≠ 0 → m % 5 ≠ 0 → m % 7 ≠ 0 →
      m ∈ ([2053, 2057, 2059, 2063, 2069, 2071, 2077, 2081, 2083, 2087, 2089, 2099, 2101, 2111, 2113, 2117, 2119, 2123, 2129, 2131, 2137, 2141, 2143, 2147, 2153, 2159, 2161, 2167, 2171, 2173, 2179, 2183, 2189, 2197, 2201, 2203, 2207, 2209, 2213, 2221, 2227, 2231, 2237, 2239, 2243, 2249, 2251, 2257, 2263, 2267, 2269, 2273, 2279, 2281, 2287, 2291, 2293, 2297, 2299, 2309, 2311, 2321, 2323, 2327] : List ℕ) := by
  decide

private lemma odd_coprime_357 (m : ℕ) (hlo : 2049 ≤ m) (hhi : m < 2329)
    (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0) (h5 : m % 5 ≠ 0) (h7 : m % 7 ≠ 0) :
    (Nat.totient^[11]) m = 1 := by
  have hm_mem : m ∈ ([2053, 2057, 2059, 2063, 2069, 2071, 2077, 2081, 2083, 2087, 2089, 2099, 2101, 2111, 2113, 2117, 2119, 2123, 2129, 2131, 2137, 2141, 2143, 2147, 2153, 2159, 2161, 2167, 2171, 2173, 2179, 2183, 2189, 2197, 2201, 2203, 2207, 2209, 2213, 2221, 2227, 2231, 2237, 2239, 2243, 2249, 2251, 2257, 2263, 2267, 2269, 2273, 2279, 2281, 2287, 2291, 2293, 2297, 2299, 2309, 2311, 2321, 2323, 2327] : List ℕ) := by
    have hk := mem_rem_fin ⟨(m - 2049) / 20, by omega⟩ ⟨(m - 2049) % 20, by omega⟩
    have hm : 2049 + 20 * ((m - 2049) / 20) + (m - 2049) % 20 = m := by omega
    simp only [hm] at hk
    exact hk h2 h3 h5 h7
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
  rcases hm_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 : Nat.totient 2053 = 2052 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2053)]
    have h2 : Nat.totient 2052 = 648 := by
      rw [show (2052 : ℕ) = 4 * 513 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 4 513)]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (513 : ℕ) = 27 * 19 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 27 19)]
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 19)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2057 = 1760 := by
      rw [show (2057 : ℕ) = 121 * 17 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 121 17)]
      rw [show (121 : ℕ) = 11 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 11) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 17)]
      try norm_num
    exact reach11_of_totient_lt (by omega) (by omega)
  · have h1 : Nat.totient 2059 = 1960 := by
      rw [show (2059 : ℕ) = 29 * 71 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 29 71)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 29)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 71)]
      try norm_num
    exact reach11_of_totient_lt (by omega) (by omega)
  · have h1 : Nat.totient 2063 = 2062 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2063)]
    have h2 : Nat.totient 2062 = 1030 := by
      rw [show (2062 : ℕ) = 2 * 1031 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1031)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 1031)]
      try norm_num
    have h3 : Nat.totient 1030 = 408 := by
      rw [show (1030 : ℕ) = 2 * 515 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 515)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [show (515 : ℕ) = 5 * 103 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 5 103)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 103)]
      try norm_num
    exact reach11_of_totient3_lt (by rw [h1, h2]; omega) (by rw [h1, h2, h3]; omega)
  · have h1 : Nat.totient 2069 = 2068 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2069)]
    have h2 : Nat.totient 2068 = 920 := by
      rw [show (2068 : ℕ) = 4 * 517 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 4 517)]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (517 : ℕ) = 11 * 47 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 11 47)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 47)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2071 = 1944 := by
      rw [show (2071 : ℕ) = 19 * 109 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 19 109)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 19)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 109)]
      try norm_num
    exact reach11_of_totient_lt (by omega) (by omega)
  · have h1 : Nat.totient 2077 = 1980 := by
      rw [show (2077 : ℕ) = 31 * 67 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 31 67)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 31)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 67)]
      try norm_num
    exact reach11_of_totient_lt (by omega) (by omega)
  · have h1 : Nat.totient 2081 = 2080 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2081)]
    have h2 : Nat.totient 2080 = 768 := by
      rw [show (2080 : ℕ) = 32 * 65 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 32 65)]
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (65 : ℕ) = 5 * 13 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 5 13)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2083 = 2082 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2083)]
    have h2 : Nat.totient 2082 = 692 := by
      rw [show (2082 : ℕ) = 2 * 1041 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1041)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [show (1041 : ℕ) = 3 * 347 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 347)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 347)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2087 = 2086 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2087)]
    have h2 : Nat.totient 2086 = 888 := by
      rw [show (2086 : ℕ) = 2 * 1043 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1043)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [show (1043 : ℕ) = 7 * 149 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 7 149)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 149)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2089 = 2088 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2089)]
    have h2 : Nat.totient 2088 = 672 := by
      rw [show (2088 : ℕ) = 8 * 261 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 8 261)]
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (261 : ℕ) = 9 * 29 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 9 29)]
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 29)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2099 = 2098 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2099)]
    have h2 : Nat.totient 2098 = 1048 := by
      rw [show (2098 : ℕ) = 2 * 1049 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1049)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 1049)]
      try norm_num
    have h3 : Nat.totient 1048 = 520 := by
      rw [show (1048 : ℕ) = 8 * 131 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 8 131)]
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 131)]
      try norm_num
    have h4 : Nat.totient 520 = 192 := by
      rw [show (520 : ℕ) = 8 * 65 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 8 65)]
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (65 : ℕ) = 5 * 13 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 5 13)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]
      try norm_num
    exact reach11_of_totient4_lt (by rw [h1, h2, h3]; omega) (by rw [h1, h2, h3, h4]; omega)
  · have h1 : Nat.totient 2101 = 1900 := by
      rw [show (2101 : ℕ) = 11 * 191 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 11 191)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 191)]
      try norm_num
    exact reach11_of_totient_lt (by omega) (by omega)
  · have h1 : Nat.totient 2111 = 2110 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2111)]
    have h2 : Nat.totient 2110 = 840 := by
      rw [show (2110 : ℕ) = 2 * 1055 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1055)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [show (1055 : ℕ) = 5 * 211 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 5 211)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 211)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2113 = 2112 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2113)]
    have h2 : Nat.totient 2112 = 640 := by
      rw [show (2112 : ℕ) = 64 * 33 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 64 33)]
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (33 : ℕ) = 3 * 11 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 11)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2117 = 2016 := by
      rw [show (2117 : ℕ) = 29 * 73 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 29 73)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 29)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 73)]
      try norm_num
    exact reach11_of_totient_lt (by omega) (by omega)
  · have h1 : Nat.totient 2119 = 1944 := by
      rw [show (2119 : ℕ) = 13 * 163 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 13 163)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 163)]
      try norm_num
    exact reach11_of_totient_lt (by omega) (by omega)
  · have h1 : Nat.totient 2123 = 1920 := by
      rw [show (2123 : ℕ) = 11 * 193 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 11 193)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 193)]
      try norm_num
    exact reach11_of_totient_lt (by omega) (by omega)
  · have h1 : Nat.totient 2129 = 2128 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2129)]
    have h2 : Nat.totient 2128 = 864 := by
      rw [show (2128 : ℕ) = 16 * 133 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 16 133)]
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (133 : ℕ) = 7 * 19 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 7 19)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 19)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2131 = 2130 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2131)]
    have h2 : Nat.totient 2130 = 560 := by
      rw [show (2130 : ℕ) = 2 * 1065 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1065)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [show (1065 : ℕ) = 3 * 355 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 355)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [show (355 : ℕ) = 5 * 71 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 5 71)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 71)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2137 = 2136 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2137)]
    have h2 : Nat.totient 2136 = 704 := by
      rw [show (2136 : ℕ) = 8 * 267 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 8 267)]
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (267 : ℕ) = 3 * 89 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 89)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 89)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2141 = 2140 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2141)]
    have h2 : Nat.totient 2140 = 848 := by
      rw [show (2140 : ℕ) = 4 * 535 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 4 535)]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (535 : ℕ) = 5 * 107 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 5 107)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 107)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2143 = 2142 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2143)]
    have h2 : Nat.totient 2142 = 576 := by
      rw [show (2142 : ℕ) = 2 * 1071 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1071)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [show (1071 : ℕ) = 9 * 119 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 9 119)]
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega)]
      rw [show (119 : ℕ) = 7 * 17 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 7 17)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 17)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2147 = 2016 := by
      rw [show (2147 : ℕ) = 19 * 113 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 19 113)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 19)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 113)]
      try norm_num
    exact reach11_of_totient_lt (by omega) (by omega)
  · have h1 : Nat.totient 2153 = 2152 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2153)]
    have h2 : Nat.totient 2152 = 1072 := by
      rw [show (2152 : ℕ) = 8 * 269 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 8 269)]
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 269)]
      try norm_num
    have h3 : Nat.totient 1072 = 528 := by
      rw [show (1072 : ℕ) = 16 * 67 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 16 67)]
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 67)]
      try norm_num
    have h4 : Nat.totient 528 = 160 := by
      rw [show (528 : ℕ) = 16 * 33 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 16 33)]
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (33 : ℕ) = 3 * 11 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 11)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]
      try norm_num
    exact reach11_of_totient4_lt (by rw [h1, h2, h3]; omega) (by rw [h1, h2, h3, h4]; omega)
  · have h1 : Nat.totient 2159 = 2016 := by
      rw [show (2159 : ℕ) = 17 * 127 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 17 127)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 17)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 127)]
      try norm_num
    exact reach11_of_totient_lt (by omega) (by omega)
  · have h1 : Nat.totient 2161 = 2160 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2161)]
    have h2 : Nat.totient 2160 = 576 := by
      rw [show (2160 : ℕ) = 16 * 135 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 16 135)]
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (135 : ℕ) = 27 * 5 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 27 5)]
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2167 = 1960 := by
      rw [show (2167 : ℕ) = 11 * 197 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 11 197)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 197)]
      try norm_num
    exact reach11_of_totient_lt (by omega) (by omega)
  · have h1 : Nat.totient 2171 = 1992 := by
      rw [show (2171 : ℕ) = 13 * 167 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 13 167)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 167)]
      try norm_num
    exact reach11_of_totient_lt (by omega) (by omega)
  · have h1 : Nat.totient 2173 = 2080 := by
      rw [show (2173 : ℕ) = 41 * 53 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 41 53)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 41)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 53)]
      try norm_num
    have h2 : Nat.totient 2080 = 768 := by
      rw [show (2080 : ℕ) = 32 * 65 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 32 65)]
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (65 : ℕ) = 5 * 13 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 5 13)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2179 = 2178 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2179)]
    have h2 : Nat.totient 2178 = 660 := by
      rw [show (2178 : ℕ) = 2 * 1089 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1089)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [show (1089 : ℕ) = 9 * 121 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 9 121)]
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega)]
      rw [show (121 : ℕ) = 11 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 11) (by omega)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2183 = 2088 := by
      rw [show (2183 : ℕ) = 37 * 59 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 37 59)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 37)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 59)]
      try norm_num
    have h2 : Nat.totient 2088 = 672 := by
      rw [show (2088 : ℕ) = 8 * 261 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 8 261)]
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (261 : ℕ) = 9 * 29 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 9 29)]
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 29)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2189 = 1980 := by
      rw [show (2189 : ℕ) = 11 * 199 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 11 199)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 199)]
      try norm_num
    exact reach11_of_totient_lt (by omega) (by omega)
  · have h1 : Nat.totient 2197 = 2028 := by rw [show (2197 : ℕ) = 13 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by omega)]; norm_num
    exact reach11_of_totient_lt (by omega) (by omega)
  · have h1 : Nat.totient 2201 = 2100 := by
      rw [show (2201 : ℕ) = 31 * 71 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 31 71)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 31)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 71)]
      try norm_num
    have h2 : Nat.totient 2100 = 480 := by
      rw [show (2100 : ℕ) = 4 * 525 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 4 525)]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (525 : ℕ) = 3 * 175 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 175)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [show (175 : ℕ) = 25 * 7 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 25 7)]
      rw [show (25 : ℕ) = 5 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2203 = 2202 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2203)]
    have h2 : Nat.totient 2202 = 732 := by
      rw [show (2202 : ℕ) = 2 * 1101 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1101)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [show (1101 : ℕ) = 3 * 367 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 367)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 367)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2207 = 2206 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2207)]
    have h2 : Nat.totient 2206 = 1102 := by
      rw [show (2206 : ℕ) = 2 * 1103 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1103)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 1103)]
      try norm_num
    have h3 : Nat.totient 1102 = 504 := by
      rw [show (1102 : ℕ) = 2 * 551 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 551)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [show (551 : ℕ) = 19 * 29 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 19 29)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 19)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 29)]
      try norm_num
    exact reach11_of_totient3_lt (by rw [h1, h2]; omega) (by rw [h1, h2, h3]; omega)
  · have h1 : Nat.totient 2209 = 2162 := by rw [show (2209 : ℕ) = 47 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 47) (by omega)]; norm_num
    have h2 : Nat.totient 2162 = 1012 := by
      rw [show (2162 : ℕ) = 2 * 1081 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1081)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [show (1081 : ℕ) = 23 * 47 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 23 47)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 23)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 47)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2213 = 2212 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2213)]
    have h2 : Nat.totient 2212 = 936 := by
      rw [show (2212 : ℕ) = 4 * 553 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 4 553)]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (553 : ℕ) = 7 * 79 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 7 79)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 79)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2221 = 2220 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2221)]
    have h2 : Nat.totient 2220 = 576 := by
      rw [show (2220 : ℕ) = 4 * 555 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 4 555)]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (555 : ℕ) = 3 * 185 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 185)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [show (185 : ℕ) = 5 * 37 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 5 37)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 37)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2227 = 2080 := by
      rw [show (2227 : ℕ) = 17 * 131 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 17 131)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 17)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 131)]
      try norm_num
    have h2 : Nat.totient 2080 = 768 := by
      rw [show (2080 : ℕ) = 32 * 65 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 32 65)]
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (65 : ℕ) = 5 * 13 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 5 13)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2231 = 2112 := by
      rw [show (2231 : ℕ) = 23 * 97 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 23 97)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 23)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 97)]
      try norm_num
    have h2 : Nat.totient 2112 = 640 := by
      rw [show (2112 : ℕ) = 64 * 33 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 64 33)]
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (33 : ℕ) = 3 * 11 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 11)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2237 = 2236 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2237)]
    have h2 : Nat.totient 2236 = 1008 := by
      rw [show (2236 : ℕ) = 4 * 559 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 4 559)]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (559 : ℕ) = 13 * 43 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 13 43)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 43)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2239 = 2238 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2239)]
    have h2 : Nat.totient 2238 = 744 := by
      rw [show (2238 : ℕ) = 2 * 1119 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1119)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [show (1119 : ℕ) = 3 * 373 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 373)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 373)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2243 = 2242 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2243)]
    have h2 : Nat.totient 2242 = 1044 := by
      rw [show (2242 : ℕ) = 2 * 1121 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1121)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [show (1121 : ℕ) = 19 * 59 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 19 59)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 19)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 59)]
      try norm_num
    have h3 : Nat.totient 1044 = 336 := by
      rw [show (1044 : ℕ) = 4 * 261 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 4 261)]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (261 : ℕ) = 9 * 29 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 9 29)]
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 29)]
      try norm_num
    exact reach11_of_totient3_lt (by rw [h1, h2]; omega) (by rw [h1, h2, h3]; omega)
  · have h1 : Nat.totient 2249 = 2064 := by
      rw [show (2249 : ℕ) = 13 * 173 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 13 173)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 173)]
      try norm_num
    have h2 : Nat.totient 2064 = 672 := by
      rw [show (2064 : ℕ) = 16 * 129 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 16 129)]
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (129 : ℕ) = 3 * 43 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 43)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 43)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2251 = 2250 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2251)]
    have h2 : Nat.totient 2250 = 600 := by
      rw [show (2250 : ℕ) = 2 * 1125 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1125)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [show (1125 : ℕ) = 9 * 125 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 9 125)]
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega)]
      rw [show (125 : ℕ) = 5 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by omega)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2257 = 2160 := by
      rw [show (2257 : ℕ) = 37 * 61 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 37 61)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 37)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 61)]
      try norm_num
    have h2 : Nat.totient 2160 = 576 := by
      rw [show (2160 : ℕ) = 16 * 135 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 16 135)]
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (135 : ℕ) = 27 * 5 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 27 5)]
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2263 = 2160 := by
      rw [show (2263 : ℕ) = 31 * 73 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 31 73)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 31)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 73)]
      try norm_num
    have h2 : Nat.totient 2160 = 576 := by
      rw [show (2160 : ℕ) = 16 * 135 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 16 135)]
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (135 : ℕ) = 27 * 5 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 27 5)]
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2267 = 2266 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2267)]
    have h2 : Nat.totient 2266 = 1020 := by
      rw [show (2266 : ℕ) = 2 * 1133 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1133)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [show (1133 : ℕ) = 11 * 103 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 11 103)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 103)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2269 = 2268 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2269)]
    have h2 : Nat.totient 2268 = 648 := by
      rw [show (2268 : ℕ) = 4 * 567 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 4 567)]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (567 : ℕ) = 81 * 7 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 81 7)]
      rw [show (81 : ℕ) = 3 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2273 = 2272 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2273)]
    have h2 : Nat.totient 2272 = 1120 := by
      rw [show (2272 : ℕ) = 32 * 71 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 32 71)]
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 71)]
      try norm_num
    have h3 : Nat.totient 1120 = 384 := by
      rw [show (1120 : ℕ) = 32 * 35 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 32 35)]
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (35 : ℕ) = 5 * 7 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 5 7)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]
      try norm_num
    exact reach11_of_totient3_lt (by rw [h1, h2]; omega) (by rw [h1, h2, h3]; omega)
  · have h1 : Nat.totient 2279 = 2184 := by
      rw [show (2279 : ℕ) = 43 * 53 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 43 53)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 43)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 53)]
      try norm_num
    have h2 : Nat.totient 2184 = 576 := by
      rw [show (2184 : ℕ) = 8 * 273 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 8 273)]
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (273 : ℕ) = 3 * 91 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 91)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [show (91 : ℕ) = 7 * 13 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 7 13)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2281 = 2280 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2281)]
    have h2 : Nat.totient 2280 = 576 := by
      rw [show (2280 : ℕ) = 8 * 285 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 8 285)]
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (285 : ℕ) = 3 * 95 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 95)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [show (95 : ℕ) = 5 * 19 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 5 19)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 19)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2287 = 2286 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2287)]
    have h2 : Nat.totient 2286 = 756 := by
      rw [show (2286 : ℕ) = 2 * 1143 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1143)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [show (1143 : ℕ) = 9 * 127 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 9 127)]
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 127)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2291 = 2184 := by
      rw [show (2291 : ℕ) = 29 * 79 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 29 79)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 29)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 79)]
      try norm_num
    have h2 : Nat.totient 2184 = 576 := by
      rw [show (2184 : ℕ) = 8 * 273 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 8 273)]
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (273 : ℕ) = 3 * 91 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 91)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [show (91 : ℕ) = 7 * 13 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 7 13)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2293 = 2292 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2293)]
    have h2 : Nat.totient 2292 = 760 := by
      rw [show (2292 : ℕ) = 4 * 573 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 4 573)]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (573 : ℕ) = 3 * 191 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 191)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 191)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2297 = 2296 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2297)]
    have h2 : Nat.totient 2296 = 960 := by
      rw [show (2296 : ℕ) = 8 * 287 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 8 287)]
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (287 : ℕ) = 7 * 41 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 7 41)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 41)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2299 = 1980 := by
      rw [show (2299 : ℕ) = 121 * 19 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 121 19)]
      rw [show (121 : ℕ) = 11 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 11) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 19)]
      try norm_num
    exact reach11_of_totient_lt (by omega) (by omega)
  · have h1 : Nat.totient 2309 = 2308 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2309)]
    have h2 : Nat.totient 2308 = 1152 := by
      rw [show (2308 : ℕ) = 4 * 577 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 4 577)]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 577)]
      try norm_num
    have h3 : Nat.totient 1152 = 384 := by
      rw [show (1152 : ℕ) = 128 * 9 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 128 9)]
      rw [show (128 : ℕ) = 2 ^ 7 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega)]
      try norm_num
    exact reach11_of_totient3_lt (by rw [h1, h2]; omega) (by rw [h1, h2, h3]; omega)
  · have h1 : Nat.totient 2311 = 2310 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2311)]
    have h2 : Nat.totient 2310 = 480 := by
      rw [show (2310 : ℕ) = 2 * 1155 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 1155)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
      rw [show (1155 : ℕ) = 3 * 385 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 385)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [show (385 : ℕ) = 5 * 77 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 5 77)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
      rw [show (77 : ℕ) = 7 * 11 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 7 11)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2321 = 2100 := by
      rw [show (2321 : ℕ) = 11 * 211 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 11 211)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 211)]
      try norm_num
    have h2 : Nat.totient 2100 = 480 := by
      rw [show (2100 : ℕ) = 4 * 525 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 4 525)]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (525 : ℕ) = 3 * 175 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 175)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [show (175 : ℕ) = 25 * 7 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 25 7)]
      rw [show (25 : ℕ) = 5 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2323 = 2200 := by
      rw [show (2323 : ℕ) = 23 * 101 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 23 101)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 23)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 101)]
      try norm_num
    have h2 : Nat.totient 2200 = 800 := by
      rw [show (2200 : ℕ) = 8 * 275 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 8 275)]
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (275 : ℕ) = 25 * 11 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 25 11)]
      rw [show (25 : ℕ) = 5 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by omega)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)
  · have h1 : Nat.totient 2327 = 2136 := by
      rw [show (2327 : ℕ) = 13 * 179 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 13 179)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 179)]
      try norm_num
    have h2 : Nat.totient 2136 = 704 := by
      rw [show (2136 : ℕ) = 8 * 267 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 8 267)]
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
      rw [show (267 : ℕ) = 3 * 89 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 3 89)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
      rw [Nat.totient_prime (by norm_num : Nat.Prime 89)]
      try norm_num
    exact reach11_of_totient2_lt (by omega) (by rw [h1, h2]; omega)

private lemma odd_big (m : ℕ) (hhi : m < 2329) (hlo : 2049 ≤ m) (h2 : m % 2 = 1) :
    (Nat.totient^[11]) m = 1 := by
  by_cases h3 : m % 3 = 0
  · have hd := totient_dvd_le (by norm_num : Nat.Prime 3) (Nat.dvd_of_mod_eq_zero h3)
    exact reach11_of_totient_lt (by omega) (by omega)
  · by_cases h5 : m % 5 = 0
    · have hd := totient_dvd_le (by norm_num : Nat.Prime 5) (Nat.dvd_of_mod_eq_zero h5)
      exact reach11_of_totient_lt (by omega) (by omega)
    · by_cases h7 : m % 7 = 0
      · have hd := totient_dvd_le (by norm_num : Nat.Prime 7) (Nat.dvd_of_mod_eq_zero h7)
        exact reach11_of_totient_lt (by omega) (by omega)
      · exact odd_coprime_357 m hlo hhi h2 h3 h5 h7

private lemma below (m : ℕ) (h0 : 0 < m) (h : m < 2329) : (Nat.totient^[11]) m = 1 := by
  rcases Nat.even_or_odd m with he | ho
  · exact reach 11 m h0 (Or.inr he) (by norm_num; omega)
  · by_cases h1 : m = 1
    · subst h1
      exact reach 11 1 h0 (Or.inl rfl) (by norm_num)
    · by_cases hb : 2049 ≤ m
      · exact odd_big m h hb (Nat.odd_iff.1 ho)
      · rw [Function.iterate_succ_apply]
        have hmod : m % 2 = 1 := Nat.odd_iff.1 ho
        have hlt : Nat.totient m < m := Nat.totient_lt m (by omega)
        have h3 : 2 < m := by omega
        exact reach 10 (Nat.totient m) (Nat.totient_pos.2 h0)
          (Or.inr (Nat.totient_even h3)) (by norm_num; omega)

private lemma totient_iter_one : ∀ d : ℕ, (Nat.totient^[d]) 1 = 1
  | 0 => rfl
  | d + 1 => by
    rw [Function.iterate_succ_apply, Nat.totient_one]
    exact totient_iter_one d

private lemma totient_2329 : Nat.totient 2329 = 2176 := by
  rw [show (2329 : ℕ) = 17 * 137 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 17 137)]
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 137)]
  try norm_num

private lemma totient_2176 : Nat.totient 2176 = 1024 := by
  rw [show (2176 : ℕ) = 128 * 17 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 128 17)]
  rw [show (128 : ℕ) = 2 ^ 7 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17)]
  norm_num

private lemma totient_pow2 (k : ℕ) : Nat.totient (2 ^ (k + 1)) = 2 ^ k := by
  rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
  simp

private lemma totient_iter_pow2 : ∀ k : ℕ, (Nat.totient^[k]) (2 ^ k) = 1
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply, totient_pow2]
    exact totient_iter_pow2 k

private lemma totient_2329_11_val : (Nat.totient^[11]) 2329 = 2 := by
  have h2 : (Nat.totient^[2]) 2329 = Nat.totient (Nat.totient 2329) := by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_zero_apply]
  have h : (Nat.totient^[11]) 2329 = (Nat.totient^[9]) (Nat.totient (Nat.totient 2329)) := by
    rw [show (11 : ℕ) = 9 + 2 by rfl, Function.iterate_add_apply, h2]
  rw [h, totient_2329, totient_2176]
  have h10 : (1024 : ℕ) = 2 ^ 10 := by norm_num
  rw [h10]
  have step : ∀ j : ℕ, (Nat.totient^[j]) (2 ^ (j + 1)) = 2 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply, totient_pow2]
      exact ih
  exact step 9

private lemma totient_2329_12 : (Nat.totient^[12]) 2329 = 1 := by
  rw [Function.iterate_succ_apply', totient_2329_11_val]
  exact Nat.totient_two

private lemma totient_2329_11 : (Nat.totient^[11]) 2329 ≠ 1 := by
  rw [totient_2329_11_val]
  omega

private lemma steps_2329 : steps 2329 = 12 := by
  unfold steps
  apply le_antisymm
  · exact Nat.sInf_le totient_2329_12
  · apply le_csInf ⟨12, totient_2329_12⟩
    intro k hk
    by_contra hlt
    have h11 : (Nat.totient^[11]) 2329 = 1 := by
      have hsplit : 11 = (11 - k) + k := by omega
      rw [hsplit, Function.iterate_add_apply, hk, totient_iter_one]
    exact totient_2329_11 h11

private lemma steps_le_11_of_lt (m : ℕ) (h0 : 0 < m) (h : m < 2329) : steps m ≤ 11 :=
  Nat.sInf_le (below m h0 h)

private lemma A007755_13 : A007755 13 = 2329 := by
  unfold A007755
  have hmem : 2329 ∈ {m : ℕ | 0 < m ∧ steps m = 13 - 1} := ⟨by norm_num, steps_2329⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨2329, hmem⟩
    intro m hm
    by_contra hlt
    have hle := steps_le_11_of_lt m hm.1 (by omega)
    have heq : steps m = 12 := hm.2
    omega

end OMA.A293715Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a293715.main) := by
  intro h
  have hp : (OMA.S_oeis_a293715.A007755 13).Prime := h 13 (by norm_num)
  rw [OMA.A293715Disproof.A007755_13] at hp
  exact absurd hp (by norm_num)
