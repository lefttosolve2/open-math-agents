import OMAReductions.R_oeis_a085574_R1

-- Step oeis-a085574.R1.H1: hypothesis H1 of reduction oeis-a085574.R1
-- Credit: @edward

open OMA.S_oeis_a085574

private def digits10Fuel : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, m => if m = 0 then [] else m % 10 :: digits10Fuel f (m / 10)

private lemma digits10Fuel_eq (f m : ℕ) (hm : m < 10 ^ f) :
    digits10Fuel f m = Nat.digits 10 m := by
  induction f generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [digits10Fuel]
  | succ f ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp [digits10Fuel]
    · simp only [digits10Fuel, hm0, ↓reduceIte]
      rw [Nat.digits_def' (by norm_num : 1 < 10) (Nat.pos_of_ne_zero hm0)]
      congr 1
      apply ih
      rw [pow_succ'] at hm
      omega

private lemma digits_pow10_sub_one (d : ℕ) :
    Nat.digits 10 (10 ^ d - 1) = List.replicate d 9 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : 1 ≤ 10 ^ d := Nat.one_le_pow _ _ (by norm_num)
    have hpos : 0 < 10 ^ (d + 1) - 1 := by
      rw [pow_succ']
      omega
    rw [Nat.digits_def' (by norm_num : 1 < 10) hpos, List.replicate_succ]
    have hmod : (10 ^ (d + 1) - 1) % 10 = 9 := by
      rw [pow_succ']
      omega
    have hdiv : (10 ^ (d + 1) - 1) / 10 = 10 ^ d - 1 := by
      rw [pow_succ']
      omega
    rw [hmod, hdiv, ih]

private lemma exists_palindrome_ge (m : ℕ) : ∃ k : ℕ, IsPalindrome (m + k) := by
  have hlt : m < 10 ^ (m + 1) := by
    have h1 : m < 10 ^ m := Nat.lt_pow_self (by norm_num : 1 < 10)
    have h2 : 10 ^ m ≤ 10 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
    omega
  refine ⟨(10 ^ (m + 1) - 1) - m, ?_⟩
  have heq : m + ((10 ^ (m + 1) - 1) - m) = 10 ^ (m + 1) - 1 := by omega
  rw [heq]
  simp only [IsPalindrome, digits_pow10_sub_one, List.reverse_replicate]

private lemma one_lt_a_of_not_pal (n : ℕ)
    (h0 : ¬ IsPalindrome (n * (n + 1) * (n + 2)))
    (h1 : ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1)) : 1 < a n := by
  unfold a
  set S : Set ℕ := {k : ℕ | IsPalindrome (n * (n + 1) * (n + 2) + k)}
  have hne : S.Nonempty := exists_palindrome_ge (n * (n + 1) * (n + 2))
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  by_contra hle
  have hle1 : sInf S ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hz | ho
  · rw [hz] at hmem
    exact h0 (by simpa [S] using hmem)
  · rw [ho] at hmem
    exact h1 hmem

private def checkN (n : ℕ) : Bool :=
  let m := n * (n + 1) * (n + 2)
  (digits10Fuel 12 m).reverse != digits10Fuel 12 m &&
  (digits10Fuel 12 (m + 1)).reverse != digits10Fuel 12 (m + 1)

private lemma checkN_sound (n : ℕ) (hn : n ≤ 5000) (hc : checkN n = true) :
    ¬ IsPalindrome (n * (n + 1) * (n + 2)) ∧
    ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1) := by
  simp only [checkN, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  have h1 : n + 1 ≤ 5001 := by omega
  have h2 : n + 2 ≤ 5002 := by omega
  have h3 : n * (n + 1) ≤ 5000 * 5001 := Nat.mul_le_mul hn h1
  have h4 : n * (n + 1) * (n + 2) ≤ 5000 * 5001 * 5002 := Nat.mul_le_mul h3 h2
  have hm1 : n * (n + 1) * (n + 2) < 10 ^ 12 := by omega
  have hm2 : n * (n + 1) * (n + 2) + 1 < 10 ^ 12 := by omega
  have d1 := digits10Fuel_eq 12 (n * (n + 1) * (n + 2)) hm1
  have d2 := digits10Fuel_eq 12 (n * (n + 1) * (n + 2) + 1) hm2
  simp only [IsPalindrome, ← d1, ← d2]
  exact hc

private def checkSpan : ℕ → ℕ → Bool
  | 0, lo => checkN lo
  | d + 1, lo => checkSpan d lo && checkSpan d (lo + 2 ^ d)

private lemma checkSpan_sound (d lo : ℕ) (hc : checkSpan d lo = true) :
    ∀ n : ℕ, lo ≤ n → n < lo + 2 ^ d → checkN n = true := by
  induction d generalizing lo with
  | zero =>
    intro n hlo hlt
    have heq : n = lo := by omega
    subst heq
    exact hc
  | succ d ih =>
    intro n hlo hlt
    simp only [checkSpan, Bool.and_eq_true] at hc
    rw [pow_succ'] at hlt
    by_cases hmid : n < lo + 2 ^ d
    · exact ih lo hc.1 n hlo hmid
    · exact ih (lo + 2 ^ d) hc.2 n (by omega) (by omega)

private lemma range_of_span (lo : ℕ) (hhi : lo + 128 ≤ 5001)
    (hc : checkSpan 7 lo = true) :
    ∀ n : ℕ, lo ≤ n → n < lo + 128 → 1 < a n := by
  intro n h1 h2
  have hn : n ≤ 5000 := by omega
  have hchk := checkSpan_sound 7 lo hc n h1 (by simpa using h2)
  have hp := checkN_sound n hn hchk
  exact one_lt_a_of_not_pal n hp.1 hp.2

private lemma s00 : ∀ n, 109 ≤ n → n < 237 → 1 < a n := range_of_span 109 (by omega) rfl
private lemma s01 : ∀ n, 237 ≤ n → n < 365 → 1 < a n := range_of_span 237 (by omega) rfl
private lemma s02 : ∀ n, 365 ≤ n → n < 493 → 1 < a n := range_of_span 365 (by omega) rfl
private lemma s03 : ∀ n, 493 ≤ n → n < 621 → 1 < a n := range_of_span 493 (by omega) rfl
private lemma s04 : ∀ n, 621 ≤ n → n < 749 → 1 < a n := range_of_span 621 (by omega) rfl
private lemma s05 : ∀ n, 749 ≤ n → n < 877 → 1 < a n := range_of_span 749 (by omega) rfl
private lemma s06 : ∀ n, 877 ≤ n → n < 1005 → 1 < a n := range_of_span 877 (by omega) rfl
private lemma s07 : ∀ n, 1005 ≤ n → n < 1133 → 1 < a n := range_of_span 1005 (by omega) rfl
private lemma s08 : ∀ n, 1133 ≤ n → n < 1261 → 1 < a n := range_of_span 1133 (by omega) rfl
private lemma s09 : ∀ n, 1261 ≤ n → n < 1389 → 1 < a n := range_of_span 1261 (by omega) rfl
private lemma s10 : ∀ n, 1389 ≤ n → n < 1517 → 1 < a n := range_of_span 1389 (by omega) rfl
private lemma s11 : ∀ n, 1517 ≤ n → n < 1645 → 1 < a n := range_of_span 1517 (by omega) rfl
private lemma s12 : ∀ n, 1645 ≤ n → n < 1773 → 1 < a n := range_of_span 1645 (by omega) rfl
private lemma s13 : ∀ n, 1773 ≤ n → n < 1901 → 1 < a n := range_of_span 1773 (by omega) rfl
private lemma s14 : ∀ n, 1901 ≤ n → n < 2029 → 1 < a n := range_of_span 1901 (by omega) rfl
private lemma s15 : ∀ n, 2029 ≤ n → n < 2157 → 1 < a n := range_of_span 2029 (by omega) rfl
private lemma s16 : ∀ n, 2157 ≤ n → n < 2285 → 1 < a n := range_of_span 2157 (by omega) rfl
private lemma s17 : ∀ n, 2285 ≤ n → n < 2413 → 1 < a n := range_of_span 2285 (by omega) rfl
private lemma s18 : ∀ n, 2413 ≤ n → n < 2541 → 1 < a n := range_of_span 2413 (by omega) rfl
private lemma s19 : ∀ n, 2541 ≤ n → n < 2669 → 1 < a n := range_of_span 2541 (by omega) rfl
private lemma s20 : ∀ n, 2669 ≤ n → n < 2797 → 1 < a n := range_of_span 2669 (by omega) rfl
private lemma s21 : ∀ n, 2797 ≤ n → n < 2925 → 1 < a n := range_of_span 2797 (by omega) rfl
private lemma s22 : ∀ n, 2925 ≤ n → n < 3053 → 1 < a n := range_of_span 2925 (by omega) rfl
private lemma s23 : ∀ n, 3053 ≤ n → n < 3181 → 1 < a n := range_of_span 3053 (by omega) rfl
private lemma s24 : ∀ n, 3181 ≤ n → n < 3309 → 1 < a n := range_of_span 3181 (by omega) rfl
private lemma s25 : ∀ n, 3309 ≤ n → n < 3437 → 1 < a n := range_of_span 3309 (by omega) rfl
private lemma s26 : ∀ n, 3437 ≤ n → n < 3565 → 1 < a n := range_of_span 3437 (by omega) rfl
private lemma s27 : ∀ n, 3565 ≤ n → n < 3693 → 1 < a n := range_of_span 3565 (by omega) rfl
private lemma s28 : ∀ n, 3693 ≤ n → n < 3821 → 1 < a n := range_of_span 3693 (by omega) rfl
private lemma s29 : ∀ n, 3821 ≤ n → n < 3949 → 1 < a n := range_of_span 3821 (by omega) rfl
private lemma s30 : ∀ n, 3949 ≤ n → n < 4077 → 1 < a n := range_of_span 3949 (by omega) rfl
private lemma s31 : ∀ n, 4077 ≤ n → n < 4205 → 1 < a n := range_of_span 4077 (by omega) rfl
private lemma s32 : ∀ n, 4205 ≤ n → n < 4333 → 1 < a n := range_of_span 4205 (by omega) rfl
private lemma s33 : ∀ n, 4333 ≤ n → n < 4461 → 1 < a n := range_of_span 4333 (by omega) rfl
private lemma s34 : ∀ n, 4461 ≤ n → n < 4589 → 1 < a n := range_of_span 4461 (by omega) rfl
private lemma s35 : ∀ n, 4589 ≤ n → n < 4717 → 1 < a n := range_of_span 4589 (by omega) rfl
private lemma s36 : ∀ n, 4717 ≤ n → n < 4845 → 1 < a n := range_of_span 4717 (by omega) rfl
private lemma s37 : ∀ n, 4845 ≤ n → n < 4973 → 1 < a n := range_of_span 4845 (by omega) rfl
private lemma s38 : ∀ n, 4873 ≤ n → n < 5001 → 1 < a n := range_of_span 4873 (by omega) rfl

private lemma merge2 {a b c : ℕ} {P : ℕ → Prop}
    (h1 : ∀ n, a ≤ n → n < b → P n) (h2 : ∀ n, b ≤ n → n < c → P n) :
    ∀ n, a ≤ n → n < c → P n := fun n ha hc =>
  if h : n < b then h1 n ha h else h2 n (by omega) hc

private lemma merge_overlap {a b b' c : ℕ} {P : ℕ → Prop} (hbb : b' ≤ b)
    (h1 : ∀ n, a ≤ n → n < b → P n) (h2 : ∀ n, b' ≤ n → n < c → P n) :
    ∀ n, a ≤ n → n < c → P n := fun n ha hc =>
  if h : n < b then h1 n ha h else h2 n (by omega) hc

private lemma b00 : ∀ n, 109 ≤ n → n < 365 → 1 < a n := merge2 s00 s01
private lemma b01 : ∀ n, 365 ≤ n → n < 621 → 1 < a n := merge2 s02 s03
private lemma b02 : ∀ n, 621 ≤ n → n < 877 → 1 < a n := merge2 s04 s05
private lemma b03 : ∀ n, 877 ≤ n → n < 1133 → 1 < a n := merge2 s06 s07
private lemma b04 : ∀ n, 1133 ≤ n → n < 1389 → 1 < a n := merge2 s08 s09
private lemma b05 : ∀ n, 1389 ≤ n → n < 1645 → 1 < a n := merge2 s10 s11
private lemma b06 : ∀ n, 1645 ≤ n → n < 1901 → 1 < a n := merge2 s12 s13
private lemma b07 : ∀ n, 1901 ≤ n → n < 2157 → 1 < a n := merge2 s14 s15
private lemma b08 : ∀ n, 2157 ≤ n → n < 2413 → 1 < a n := merge2 s16 s17
private lemma b09 : ∀ n, 2413 ≤ n → n < 2669 → 1 < a n := merge2 s18 s19
private lemma b10 : ∀ n, 2669 ≤ n → n < 2925 → 1 < a n := merge2 s20 s21
private lemma b11 : ∀ n, 2925 ≤ n → n < 3181 → 1 < a n := merge2 s22 s23
private lemma b12 : ∀ n, 3181 ≤ n → n < 3437 → 1 < a n := merge2 s24 s25
private lemma b13 : ∀ n, 3437 ≤ n → n < 3693 → 1 < a n := merge2 s26 s27
private lemma b14 : ∀ n, 3693 ≤ n → n < 3949 → 1 < a n := merge2 s28 s29
private lemma b15 : ∀ n, 3949 ≤ n → n < 4205 → 1 < a n := merge2 s30 s31
private lemma b16 : ∀ n, 4205 ≤ n → n < 4461 → 1 < a n := merge2 s32 s33
private lemma b17 : ∀ n, 4461 ≤ n → n < 4717 → 1 < a n := merge2 s34 s35
private lemma b18 : ∀ n, 4717 ≤ n → n < 4973 → 1 < a n := merge2 s36 s37
private lemma b19 : ∀ n, 4717 ≤ n → n < 5001 → 1 < a n := merge_overlap (by omega) b18 s38

private lemma c00 : ∀ n, 109 ≤ n → n < 621 → 1 < a n := merge2 b00 b01
private lemma c01 : ∀ n, 621 ≤ n → n < 1133 → 1 < a n := merge2 b02 b03
private lemma c02 : ∀ n, 1133 ≤ n → n < 1645 → 1 < a n := merge2 b04 b05
private lemma c03 : ∀ n, 1645 ≤ n → n < 2157 → 1 < a n := merge2 b06 b07
private lemma c04 : ∀ n, 2157 ≤ n → n < 2669 → 1 < a n := merge2 b08 b09
private lemma c05 : ∀ n, 2669 ≤ n → n < 3181 → 1 < a n := merge2 b10 b11
private lemma c06 : ∀ n, 3181 ≤ n → n < 3693 → 1 < a n := merge2 b12 b13
private lemma c07 : ∀ n, 3693 ≤ n → n < 4205 → 1 < a n := merge2 b14 b15
private lemma c08 : ∀ n, 4205 ≤ n → n < 4717 → 1 < a n := merge2 b16 b17

private lemma d00 : ∀ n, 109 ≤ n → n < 1133 → 1 < a n := merge2 c00 c01
private lemma d01 : ∀ n, 1133 ≤ n → n < 2157 → 1 < a n := merge2 c02 c03
private lemma d02 : ∀ n, 2157 ≤ n → n < 3181 → 1 < a n := merge2 c04 c05
private lemma d03 : ∀ n, 3181 ≤ n → n < 4205 → 1 < a n := merge2 c06 c07
private lemma d04 : ∀ n, 4205 ≤ n → n < 5001 → 1 < a n := merge2 c08 b19

private lemma e00 : ∀ n, 109 ≤ n → n < 2157 → 1 < a n := merge2 d00 d01
private lemma e01 : ∀ n, 2157 ≤ n → n < 4205 → 1 < a n := merge2 d02 d03
private lemma e02 : ∀ n, 109 ≤ n → n < 4205 → 1 < a n := merge2 e00 e01
private lemma e_all : ∀ n, 109 ≤ n → n < 5001 → 1 < a n := merge2 e02 d04

theorem OMA.solution : OMA.R_oeis_a085574_R1.H1 := by
  intro n hn1 hn2
  exact e_all n hn1 (by omega)
