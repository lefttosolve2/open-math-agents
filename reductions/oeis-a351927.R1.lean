import OMAStatements.S_oeis_a351927

/-!
Reduction oeis-a351927.R1 of A351927 (`2^n` has a digit `0` in base 3 for every `n > 15`).
-- Credit: @loopstudioapp

Since `2` is a primitive root mod `3^8` of order `4374 = 2 * 3^7`, the residue `2^n mod 3^8` (the
last eight ternary digits of `2^n`) depends only on `n mod 4374`. For `n > 15` we have
`2^n ≥ 2^16 > 3^8`, so all eight of these positions are genuine digits of `2^n`. A kernel
computation shows that for 4118 of the 4374 classes these eight digits already contain a `0`,
which settles those classes outright (about 94% of all `n`). The 256 remaining classes (exactly
`2^8` of them: each extra ternary digit halves the survivors) are split, in increasing order, into
H1 to H4 with 64 classes each.
-/

namespace OMA.R_oeis_a351927_R1

/-- The first 64 of the 256 classes mod 4374 not settled by the last eight ternary digits. -/
def H1 : Prop := ∀ n : ℕ, 15 < n → n % 4374 ∈ ({15, 32, 40, 50, 86, 98, 101, 104, 135, 143, 155, 159, 190, 194, 212, 248, 263, 266, 267, 269, 280, 296, 299, 305, 315, 317, 364, 393, 405, 458, 476, 518, 531, 550, 568, 572, 575, 584, 587, 680, 717, 730, 734, 749, 755, 766, 785, 801, 809, 838, 874, 890, 893, 945, 962, 1012, 1048, 1061, 1107, 1125, 1127, 1149, 1156, 1162} : Finset ℕ) →
  0 ∈ Nat.digits 3 (2 ^ n)

/-- The second 64 of the 256 classes mod 4374 not settled by the last eight ternary digits. -/
def H2 : Prop := ∀ n : ℕ, 15 < n → n % 4374 ∈ ({1215, 1277, 1295, 1336, 1341, 1360, 1372, 1376, 1377, 1379, 1394, 1401, 1430, 1455, 1473, 1480, 1498, 1503, 1544, 1559, 1606, 1611, 1613, 1617, 1648, 1702, 1706, 1725, 1727, 1738, 1763, 1822, 1851, 1880, 1889, 1900, 1916, 1917, 1919, 1930, 1934, 1959, 2020, 2030, 2033, 2045, 2096, 2103, 2121, 2128, 2175, 2186, 2187, 2188, 2189, 2192, 2195, 2211, 2213, 2259, 2267, 2313, 2332, 2344} : Finset ℕ) →
  0 ∈ Nat.digits 3 (2 ^ n)

/-- The third 64 of the 256 classes mod 4374 not settled by the last eight ternary digits. -/
def H3 : Prop := ∀ n : ℕ, 15 < n → n % 4374 ∈ ({2351, 2373, 2375, 2405, 2420, 2427, 2429, 2452, 2470, 2480, 2494, 2506, 2512, 2519, 2534, 2565, 2573, 2578, 2582, 2614, 2620, 2642, 2661, 2672, 2675, 2681, 2696, 2726, 2747, 2753, 2782, 2794, 2823, 2830, 2835, 2837, 2852, 2872, 2902, 2915, 2938, 2948, 2961, 2966, 3014, 3020, 3051, 3059, 3064, 3069, 3110, 3128, 3160, 3179, 3182, 3212, 3215, 3231, 3233, 3321, 3338, 3347, 3358, 3375} : Finset ℕ) →
  0 ∈ Nat.digits 3 (2 ^ n)

/-- The fourth 64 of the 256 classes mod 4374 not settled by the last eight ternary digits. -/
def H4 : Prop := ∀ n : ℕ, 15 < n → n % 4374 ∈ ({3377, 3388, 3417, 3434, 3447, 3466, 3478, 3484, 3500, 3554, 3561, 3579, 3586, 3596, 3644, 3645, 3647, 3653, 3665, 3669, 3682, 3701, 3754, 3771, 3802, 3806, 3831, 3833, 3861, 3863, 3885, 3887, 3910, 3938, 3952, 3970, 3992, 4031, 4036, 4040, 4041, 4043, 4065, 4100, 4119, 4130, 4131, 4133, 4139, 4154, 4184, 4193, 4205, 4240, 4257, 4276, 4281, 4292, 4317, 4330, 4346, 4360, 4371, 4373} : Finset ℕ) →
  0 ∈ Nat.digits 3 (2 ^ n)

lemma zero_digit (i : ℕ) : ∀ x : ℕ, 3 ^ (i + 1) ≤ x → x / 3 ^ i % 3 = 0 → 0 ∈ Nat.digits 3 x := by
  induction i with
  | zero =>
    intro x hx h
    have hx0 : 0 < x := by simp at hx; omega
    rw [Nat.digits_def' (by norm_num) hx0]
    simp only [pow_zero, Nat.div_one] at h
    rw [h]; exact List.mem_cons_self
  | succ i ih =>
    intro x hx h
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    apply ih (x / 3)
    · rw [Nat.le_div_iff_mul_le (by norm_num)]
      calc 3 ^ (i + 1) * 3 = 3 ^ (i + 1 + 1) := by ring
        _ ≤ x := hx
    · rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h

lemma digit_mod (x i : ℕ) (hi : i < 8) : x / 3 ^ i % 3 = x % 6561 / 3 ^ i % 3 := by
  have hd : 3 ^ i * 3 ∣ 6561 := by
    rw [← pow_succ, show (6561 : ℕ) = 3 ^ 8 by norm_num]
    exact Nat.pow_dvd_pow 3 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 6561),
    Nat.mod_mod_of_dvd x hd]

lemma pow_period : 2 ^ 4374 % 6561 = 1 := by decide +kernel

lemma pow_mod_red (n : ℕ) : 2 ^ n % 6561 = 2 ^ (n % 4374) % 6561 := by
  conv_lhs => rw [← Nat.div_add_mod n 4374, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, pow_period, one_pow]
  simp

set_option maxRecDepth 20000 in
lemma chk : (List.range 4374).all (fun c =>
    (List.range 8).any (fun i => 2 ^ c % 6561 / 3 ^ i % 3 == 0) ||
    decide (c ∈ ({15, 32, 40, 50, 86, 98, 101, 104, 135, 143, 155, 159, 190, 194, 212, 248, 263, 266, 267, 269, 280, 296, 299, 305, 315, 317, 364, 393, 405, 458, 476, 518, 531, 550, 568, 572, 575, 584, 587, 680, 717, 730, 734, 749, 755, 766, 785, 801, 809, 838, 874, 890, 893, 945, 962, 1012, 1048, 1061, 1107, 1125, 1127, 1149, 1156, 1162} : Finset ℕ)) || decide (c ∈ ({1215, 1277, 1295, 1336, 1341, 1360, 1372, 1376, 1377, 1379, 1394, 1401, 1430, 1455, 1473, 1480, 1498, 1503, 1544, 1559, 1606, 1611, 1613, 1617, 1648, 1702, 1706, 1725, 1727, 1738, 1763, 1822, 1851, 1880, 1889, 1900, 1916, 1917, 1919, 1930, 1934, 1959, 2020, 2030, 2033, 2045, 2096, 2103, 2121, 2128, 2175, 2186, 2187, 2188, 2189, 2192, 2195, 2211, 2213, 2259, 2267, 2313, 2332, 2344} : Finset ℕ)) ||
    decide (c ∈ ({2351, 2373, 2375, 2405, 2420, 2427, 2429, 2452, 2470, 2480, 2494, 2506, 2512, 2519, 2534, 2565, 2573, 2578, 2582, 2614, 2620, 2642, 2661, 2672, 2675, 2681, 2696, 2726, 2747, 2753, 2782, 2794, 2823, 2830, 2835, 2837, 2852, 2872, 2902, 2915, 2938, 2948, 2961, 2966, 3014, 3020, 3051, 3059, 3064, 3069, 3110, 3128, 3160, 3179, 3182, 3212, 3215, 3231, 3233, 3321, 3338, 3347, 3358, 3375} : Finset ℕ)) || decide (c ∈ ({3377, 3388, 3417, 3434, 3447, 3466, 3478, 3484, 3500, 3554, 3561, 3579, 3586, 3596, 3644, 3645, 3647, 3653, 3665, 3669, 3682, 3701, 3754, 3771, 3802, 3806, 3831, 3833, 3861, 3863, 3885, 3887, 3910, 3938, 3952, 3970, 3992, 4031, 4036, 4040, 4041, 4043, 4065, 4100, 4119, 4130, 4131, 4133, 4139, 4154, 4184, 4193, 4205, 4240, 4257, 4276, 4281, 4292, 4317, 4330, 4346, 4360, 4371, 4373} : Finset ℕ))) = true := by
  decide +kernel

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a351927.main := by
  intro h1 h2 h3 h4 n hn
  by_cases c1 : n % 4374 ∈ ({15, 32, 40, 50, 86, 98, 101, 104, 135, 143, 155, 159, 190, 194, 212, 248, 263, 266, 267, 269, 280, 296, 299, 305, 315, 317, 364, 393, 405, 458, 476, 518, 531, 550, 568, 572, 575, 584, 587, 680, 717, 730, 734, 749, 755, 766, 785, 801, 809, 838, 874, 890, 893, 945, 962, 1012, 1048, 1061, 1107, 1125, 1127, 1149, 1156, 1162} : Finset ℕ)
  · exact h1 n hn c1
  by_cases c2 : n % 4374 ∈ ({1215, 1277, 1295, 1336, 1341, 1360, 1372, 1376, 1377, 1379, 1394, 1401, 1430, 1455, 1473, 1480, 1498, 1503, 1544, 1559, 1606, 1611, 1613, 1617, 1648, 1702, 1706, 1725, 1727, 1738, 1763, 1822, 1851, 1880, 1889, 1900, 1916, 1917, 1919, 1930, 1934, 1959, 2020, 2030, 2033, 2045, 2096, 2103, 2121, 2128, 2175, 2186, 2187, 2188, 2189, 2192, 2195, 2211, 2213, 2259, 2267, 2313, 2332, 2344} : Finset ℕ)
  · exact h2 n hn c2
  by_cases c3 : n % 4374 ∈ ({2351, 2373, 2375, 2405, 2420, 2427, 2429, 2452, 2470, 2480, 2494, 2506, 2512, 2519, 2534, 2565, 2573, 2578, 2582, 2614, 2620, 2642, 2661, 2672, 2675, 2681, 2696, 2726, 2747, 2753, 2782, 2794, 2823, 2830, 2835, 2837, 2852, 2872, 2902, 2915, 2938, 2948, 2961, 2966, 3014, 3020, 3051, 3059, 3064, 3069, 3110, 3128, 3160, 3179, 3182, 3212, 3215, 3231, 3233, 3321, 3338, 3347, 3358, 3375} : Finset ℕ)
  · exact h3 n hn c3
  by_cases c4 : n % 4374 ∈ ({3377, 3388, 3417, 3434, 3447, 3466, 3478, 3484, 3500, 3554, 3561, 3579, 3586, 3596, 3644, 3645, 3647, 3653, 3665, 3669, 3682, 3701, 3754, 3771, 3802, 3806, 3831, 3833, 3861, 3863, 3885, 3887, 3910, 3938, 3952, 3970, 3992, 4031, 4036, 4040, 4041, 4043, 4065, 4100, 4119, 4130, 4131, 4133, 4139, 4154, 4184, 4193, 4205, 4240, 4257, 4276, 4281, 4292, 4317, 4330, 4346, 4360, 4371, 4373} : Finset ℕ)
  · exact h4 n hn c4
  have hc := chk
  rw [List.all_eq_true] at hc
  have h := hc (n % 4374) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  simp only [decide_eq_false c1, decide_eq_false c2, decide_eq_false c3, decide_eq_false c4,
    Bool.or_false, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨i, hi, hz⟩ := h
  apply zero_digit i (2 ^ n)
  · calc 3 ^ (i + 1) ≤ 3 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ 16 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [digit_mod _ i hi, pow_mod_red]
    exact hz

end OMA.R_oeis_a351927_R1
