import OMAStatements.S_oeis_a116943

/-!
Reduction oeis-a116943.R1 of A116943 (2^n has a base-5 digit 4 or a non-final digit 3, n ≥ 9).

Since 2 is a primitive root mod 5^5 of order 2500, the residue 2^n mod 3125 (the last five
base-5 digits of 2^n) depends only on n mod 2500. A nonzero digit value at position i forces
2^n ≥ 5^i, so that digit really occurs in the expansion. A kernel computation shows that for
2257 of the 2500 classes these five digits already contain a 4, or a 3 in one of the four
non-final positions, which settles those classes outright for every n. The 243 remaining classes
are split, in increasing order, into H1 to H4.

Credit: @loopstudioapp
-/

namespace OMA.R_oeis_a116943_R1

open OMA.S_oeis_a116943

/-- The first 61 of the 243 classes mod 2500 not settled by the last five base-5 digits. -/
def H1 : Prop := ∀ n : ℕ, 9 ≤ n → n % 2500 ∈ ({0, 1, 3, 5, 7, 8, 21, 25, 39, 48, 63, 85, 101, 105, 107, 108, 125, 141, 149, 163, 167, 176, 185, 188, 199, 200, 205, 209, 219, 225, 248, 249, 267, 280, 287, 303, 308, 309, 321, 340, 341, 383, 387, 403, 419, 429, 463, 485, 488, 499, 501, 505, 521, 539, 540, 548, 549, 563, 585, 605, 607} : Finset ℕ) →
  0 < a n

/-- The second 61 of the 243 classes mod 2500 not settled by the last five base-5 digits. -/
def H2 : Prop := ∀ n : ℕ, 9 ≤ n → n % 2500 ∈ ({608, 609, 616, 640, 641, 656, 667, 680, 685, 699, 700, 701, 705, 716, 719, 749, 767, 780, 787, 803, 809, 841, 856, 867, 876, 887, 888, 900, 907, 916, 919, 921, 929, 948, 956, 963, 976, 980, 987, 999, 1000, 1001, 1005, 1008, 1021, 1029, 1039, 1040, 1049, 1083, 1099, 1105, 1109, 1116, 1139, 1156, 1176, 1188, 1201, 1205, 1216} : Finset ℕ) →
  0 < a n

/-- The third 61 of the 243 classes mod 2500 not settled by the last five base-5 digits. -/
def H3 : Prop := ∀ n : ℕ, 9 ≤ n → n % 2500 ∈ ({1219, 1241, 1248, 1249, 1267, 1308, 1309, 1319, 1329, 1340, 1341, 1367, 1376, 1387, 1388, 1400, 1407, 1421, 1439, 1476, 1480, 1483, 1487, 1488, 1503, 1507, 1525, 1529, 1548, 1549, 1583, 1599, 1601, 1608, 1609, 1625, 1639, 1640, 1649, 1663, 1680, 1688, 1700, 1701, 1709, 1725, 1741, 1780, 1819, 1821, 1829, 1856, 1867, 1883, 1903, 1907, 1916, 1921, 1939, 1948, 1956} : Finset ℕ) →
  0 < a n

/-- The fourth 60 of the 243 classes mod 2500 not settled by the last five base-5 digits. -/
def H4 : Prop := ∀ n : ℕ, 9 ≤ n → n % 2500 ∈ ({1983, 1985, 1987, 1988, 2000, 2003, 2007, 2008, 2025, 2029, 2040, 2063, 2083, 2085, 2099, 2101, 2107, 2116, 2125, 2139, 2140, 2141, 2149, 2156, 2163, 2167, 2176, 2180, 2185, 2199, 2209, 2216, 2225, 2241, 2248, 2287, 2303, 2308, 2319, 2321, 2329, 2340, 2356, 2376, 2383, 2388, 2400, 2403, 2416, 2419, 2429, 2439, 2448, 2456, 2463, 2476, 2480, 2483, 2485, 2499} : Finset ℕ) →
  0 < a n

lemma digit_mem (d : ℕ) (hd : d ≠ 0) : ∀ i x : ℕ, x / 5 ^ i % 5 = d → d ∈ Nat.digits 5 x := by
  intro i
  induction i with
  | zero =>
    intro x h
    simp only [pow_zero, Nat.div_one] at h
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · simp at h; omega
      · exact hx
    rw [Nat.digits_def' (by norm_num) hx0, h]
    exact List.mem_cons_self
  | succ i ih =>
    intro x h
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · simp at h; omega
      · exact hx
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    apply ih (x / 5)
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact h

lemma tail_mem (i x : ℕ) (h : x / 5 ^ (i + 1) % 5 = 3) : 3 ∈ (Nat.digits 5 x).tail := by
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp at h
    · exact hx
  rw [Nat.digits_def' (by norm_num) hx0, List.tail_cons]
  apply digit_mem 3 (by norm_num) i (x / 5)
  rw [Nat.div_div_eq_div_mul, ← pow_succ']
  exact h

lemma digit_mod (x i : ℕ) (hi : i < 5) : x / 5 ^ i % 5 = x % 3125 / 5 ^ i % 5 := by
  have hd : 5 ^ i * 5 ∣ 3125 := by
    rw [← pow_succ, show (3125 : ℕ) = 5 ^ 5 by norm_num]
    exact Nat.pow_dvd_pow 5 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 3125),
    Nat.mod_mod_of_dvd x hd]

lemma pow_period : 2 ^ 2500 % 3125 = 1 := by decide +kernel

lemma pow_mod_red (n : ℕ) : 2 ^ n % 3125 = 2 ^ (n % 2500) % 3125 := by
  conv_lhs => rw [← Nat.div_add_mod n 2500, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, pow_period, one_pow]
  simp

set_option maxRecDepth 20000 in
lemma chk : (List.range 2500).all (fun c =>
    (List.range 5).any (fun i => 2 ^ c % 3125 / 5 ^ i % 5 == 4) ||
    (List.range 4).any (fun i => 2 ^ c % 3125 / 5 ^ (i + 1) % 5 == 3) ||
    decide (c ∈ ({0, 1, 3, 5, 7, 8, 21, 25, 39, 48, 63, 85, 101, 105, 107, 108, 125, 141, 149, 163, 167, 176, 185, 188, 199, 200, 205, 209, 219, 225, 248, 249, 267, 280, 287, 303, 308, 309, 321, 340, 341, 383, 387, 403, 419, 429, 463, 485, 488, 499, 501, 505, 521, 539, 540, 548, 549, 563, 585, 605, 607} : Finset ℕ)) ||
    decide (c ∈ ({608, 609, 616, 640, 641, 656, 667, 680, 685, 699, 700, 701, 705, 716, 719, 749, 767, 780, 787, 803, 809, 841, 856, 867, 876, 887, 888, 900, 907, 916, 919, 921, 929, 948, 956, 963, 976, 980, 987, 999, 1000, 1001, 1005, 1008, 1021, 1029, 1039, 1040, 1049, 1083, 1099, 1105, 1109, 1116, 1139, 1156, 1176, 1188, 1201, 1205, 1216} : Finset ℕ)) ||
    decide (c ∈ ({1219, 1241, 1248, 1249, 1267, 1308, 1309, 1319, 1329, 1340, 1341, 1367, 1376, 1387, 1388, 1400, 1407, 1421, 1439, 1476, 1480, 1483, 1487, 1488, 1503, 1507, 1525, 1529, 1548, 1549, 1583, 1599, 1601, 1608, 1609, 1625, 1639, 1640, 1649, 1663, 1680, 1688, 1700, 1701, 1709, 1725, 1741, 1780, 1819, 1821, 1829, 1856, 1867, 1883, 1903, 1907, 1916, 1921, 1939, 1948, 1956} : Finset ℕ)) ||
    decide (c ∈ ({1983, 1985, 1987, 1988, 2000, 2003, 2007, 2008, 2025, 2029, 2040, 2063, 2083, 2085, 2099, 2101, 2107, 2116, 2125, 2139, 2140, 2141, 2149, 2156, 2163, 2167, 2176, 2180, 2185, 2199, 2209, 2216, 2225, 2241, 2248, 2287, 2303, 2308, 2319, 2321, 2329, 2340, 2356, 2376, 2383, 2388, 2400, 2403, 2416, 2419, 2429, 2439, 2448, 2456, 2463, 2476, 2480, 2483, 2485, 2499} : Finset ℕ))) = true := by
  decide +kernel

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a116943.main := by
  intro h1 h2 h3 h4 n hn
  by_cases c1 : n % 2500 ∈ ({0, 1, 3, 5, 7, 8, 21, 25, 39, 48, 63, 85, 101, 105, 107, 108, 125, 141, 149, 163, 167, 176, 185, 188, 199, 200, 205, 209, 219, 225, 248, 249, 267, 280, 287, 303, 308, 309, 321, 340, 341, 383, 387, 403, 419, 429, 463, 485, 488, 499, 501, 505, 521, 539, 540, 548, 549, 563, 585, 605, 607} : Finset ℕ)
  · exact h1 n hn c1
  by_cases c2 : n % 2500 ∈ ({608, 609, 616, 640, 641, 656, 667, 680, 685, 699, 700, 701, 705, 716, 719, 749, 767, 780, 787, 803, 809, 841, 856, 867, 876, 887, 888, 900, 907, 916, 919, 921, 929, 948, 956, 963, 976, 980, 987, 999, 1000, 1001, 1005, 1008, 1021, 1029, 1039, 1040, 1049, 1083, 1099, 1105, 1109, 1116, 1139, 1156, 1176, 1188, 1201, 1205, 1216} : Finset ℕ)
  · exact h2 n hn c2
  by_cases c3 : n % 2500 ∈ ({1219, 1241, 1248, 1249, 1267, 1308, 1309, 1319, 1329, 1340, 1341, 1367, 1376, 1387, 1388, 1400, 1407, 1421, 1439, 1476, 1480, 1483, 1487, 1488, 1503, 1507, 1525, 1529, 1548, 1549, 1583, 1599, 1601, 1608, 1609, 1625, 1639, 1640, 1649, 1663, 1680, 1688, 1700, 1701, 1709, 1725, 1741, 1780, 1819, 1821, 1829, 1856, 1867, 1883, 1903, 1907, 1916, 1921, 1939, 1948, 1956} : Finset ℕ)
  · exact h3 n hn c3
  by_cases c4 : n % 2500 ∈ ({1983, 1985, 1987, 1988, 2000, 2003, 2007, 2008, 2025, 2029, 2040, 2063, 2083, 2085, 2099, 2101, 2107, 2116, 2125, 2139, 2140, 2141, 2149, 2156, 2163, 2167, 2176, 2180, 2185, 2199, 2209, 2216, 2225, 2241, 2248, 2287, 2303, 2308, 2319, 2321, 2329, 2340, 2356, 2376, 2383, 2388, 2400, 2403, 2416, 2419, 2429, 2439, 2448, 2456, 2463, 2476, 2480, 2483, 2485, 2499} : Finset ℕ)
  · exact h4 n hn c4
  have hc := chk
  rw [List.all_eq_true] at hc
  have h := hc (n % 2500) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  simp only [decide_eq_false c1, decide_eq_false c2, decide_eq_false c3, decide_eq_false c4,
    Bool.or_false, Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  unfold a
  rcases h with ⟨i, hi, hz⟩ | ⟨i, hi, hz⟩
  · have hm : 4 ∈ Nat.digits 5 (2 ^ n) := by
      apply digit_mem 4 (by norm_num) i
      rw [digit_mod _ i hi, pow_mod_red]
      exact hz
    have := List.count_pos_iff.mpr hm
    omega
  · have hm : 3 ∈ (Nat.digits 5 (2 ^ n)).tail := by
      apply tail_mem i
      rw [digit_mod _ (i + 1) (by omega), pow_mod_red]
      exact hz
    have := List.count_pos_iff.mpr hm
    omega

end OMA.R_oeis_a116943_R1
