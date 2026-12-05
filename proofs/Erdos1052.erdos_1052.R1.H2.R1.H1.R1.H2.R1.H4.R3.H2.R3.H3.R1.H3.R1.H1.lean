import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R1

/-!
# Erdős 1052, step `R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H3.R1.H1`

For a unitary perfect `n` whose only odd square prime factor is `17` (with `4 ∣ v₁₇(n)`),
`5 ∣ n`, `139 ∣ n` and `v₂(n) ≥ 20`, each of `31, 61, 67, 127, 271` divides `n`.

Proof: suppose `x ∈ {31, 61, 67, 127, 271}` does not divide `n`. Write the unitary-perfect
identity as `(2^m+1)(1+17^e)∏(p+1) = 2^(m+1)·17^e·∏p` over the simple odd primes `P`.
Then `3` has only `5` as supplier, and `5` and `7` have only `139`. We apply the supplier-forest
bound `master_gen` from the `R1.H2.R1.H1.R1` ancestor with refined weights `β`.
At a node `c`, the predecessors `q` (primes with `c` the least odd prime other than 17 dividing
`q+1`) satisfy `q + 1 = c·2^i·17^j` or `q + 1 ≥ 2c²` (`pred_form`). So only finitely many
predecessors need listing (`enum*`). The leaves (`q+1 = 2^k·17^j`) are listed up to explicit
bounds (`leaf_class`), and the rest is bounded geometrically (`tails`). Without `x`, the product
of the weights stays below `2`, which is a contradiction.

The `2^m` and `17^e` factor estimates (`h2m`, `hKK`) are copied from the parent reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1` (Credit: @jack-uf).
The doubling argument for the Mersenne tail in `tails` follows `mersenne_bound` in the
ancestor reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1` (Credit: @adammcarter).
-/

namespace OMA.Leaf1052_R3H2R3H3R1H3R1H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen kernel_balance_one B_anti B_nonneg
  one_add_le_B tail_bound fiber_bound zleaf_bound two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem pred_form {c q : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : c ∣ q + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({17} : Finset ℕ) → c' ∣ q + 1 → c ≤ c') :
    (∃ i j, q + 1 = c * 2 ^ i * 17 ^ j) ∨ 2 * c * c ≤ q + 1 := by
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by rintro rfl; omega
  by_cases h : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ k → c' = 17
  · obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq hk0 h
    left
    exact ⟨i, j, by rw [hk, hij]; ring⟩
  · right
    push Not at h
    obtain ⟨c', hc', hc'2, hc'k, hc'17⟩ := h
    have hle : c ≤ c' := hmin c' hc' hc'2 (by simpa using hc'17) (hk ▸ Dvd.dvd.mul_left hc'k c)
    have h2 : 2 ∣ q + 1 := by
      rcases hq.eq_two_or_odd with h | h
      · exact absurd h hq2
      · omega
    have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
    have h2k : 2 ∣ k := by
      rw [hk] at h2
      exact hcop.dvd_of_dvd_mul_left h2
    have hcop2 : Nat.Coprime 2 c' := (Nat.coprime_primes Nat.prime_two hc').mpr (Ne.symm hc'2)
    have hdk : 2 * c' ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 h2k hc'k
    have hkle : 2 * c' ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdk
    rw [hk]
    nlinarith

private theorem leaf_class {q k j : ℕ} (hq : q.Prime) (h : q + 1 = 2 ^ k * 17 ^ j) :
    q ∈ ({3, 7, 31, 127, 8191, 131071, 524287, 67, 271, 1087, 577, 2311, 78607} : Finset ℕ) ∨
    ((j = 0 ∧ 31 ≤ k) ∨ (j = 1 ∧ 14 ≤ k) ∨ (j = 2 ∧ 10 ≤ k) ∨ (j = 3 ∧ 6 ≤ k) ∨ 4 ≤ j) := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | rfl | rfl | hj
  · by_cases hk : 31 ≤ k
    · exact Or.inr (Or.inl ⟨rfl, hk⟩)
    · left
      have hq' : q = 2 ^ k * 17 ^ 0 - 1 := by omega
      subst hq'
      interval_cases k <;> first | (norm_num at hq; done) | simp
  · by_cases hk : 14 ≤ k
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hk⟩))
    · left
      have hq' : q = 2 ^ k * 17 ^ 1 - 1 := by omega
      subst hq'
      interval_cases k <;> first | (norm_num at hq; done) | simp
  · by_cases hk : 10 ≤ k
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hk⟩)))
    · left
      have hq' : q = 2 ^ k * 17 ^ 2 - 1 := by omega
      subst hq'
      interval_cases k <;> first | (norm_num at hq; done) | simp
  · by_cases hk : 6 ≤ k
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hk⟩))))
    · left
      have hq' : q = 2 ^ k * 17 ^ 3 - 1 := by omega
      subst hq'
      interval_cases k <;> first | (norm_num at hq; done) | simp
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hj))))

private theorem tails (T : Finset ℕ) (K J : ℕ → ℕ)
    (hT : ∀ q ∈ T, q + 1 = 2 ^ K q * 17 ^ J q ∧ 1 ≤ K q ∧
      ((J q = 0 ∧ 31 ≤ K q) ∨ (J q = 1 ∧ 14 ≤ K q) ∨ (J q = 2 ∧ 10 ≤ K q) ∨
        (J q = 3 ∧ 6 ≤ K q) ∨ 4 ≤ J q)) :
    ∏ q ∈ T, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (2147483648 / 2147483644) * ((139264 / 139262) * ((147968 / 147966) *
        ((157216 / 157214) * (83521 / 83518)))) := by
  have hge1 : ∀ q ∈ T, 1 ≤ q := by
    intro q hq
    obtain ⟨h, hk, -⟩ := hT q hq
    have h1 : 2 ^ 1 ≤ 2 ^ K q := Nat.pow_le_pow_right (by norm_num) hk
    have h2 : 1 ≤ 17 ^ J q := Nat.one_le_pow _ _ (by norm_num)
    have := Nat.mul_le_mul h1 h2
    omega
  have hnn : ∀ S ⊆ T, 0 ≤ ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := fun S hS =>
    Finset.prod_nonneg fun q hq => B_nonneg (hge1 q (hS hq))
  set f : ℕ → ℚ := fun q => (((q : ℚ) + 1) / ((q : ℚ) - 1)) with hf
  -- piece 0
  set T0 := T.filter (fun q => J q = 0)
  set R0 := T.filter (fun q => ¬ J q = 0)
  set T1 := R0.filter (fun q => J q = 1)
  set R1 := R0.filter (fun q => ¬ J q = 1)
  set T2 := R1.filter (fun q => J q = 2)
  set R2 := R1.filter (fun q => ¬ J q = 2)
  set T3 := R2.filter (fun q => J q = 3)
  set T4 := R2.filter (fun q => ¬ J q = 3)
  have mT0 : ∀ q ∈ T0, q ∈ T ∧ J q = 0 := fun q hq => Finset.mem_filter.mp hq
  have mT1 : ∀ q ∈ T1, q ∈ T ∧ J q = 1 := fun q hq =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1, (Finset.mem_filter.mp hq).2⟩
  have mR1 : ∀ q ∈ R1, q ∈ T ∧ J q ≠ 0 ∧ J q ≠ 1 := fun q hq =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2, (Finset.mem_filter.mp hq).2⟩
  have mT2 : ∀ q ∈ T2, q ∈ T ∧ J q = 2 := fun q hq =>
    ⟨(mR1 q (Finset.mem_filter.mp hq).1).1, (Finset.mem_filter.mp hq).2⟩
  have mR2 : ∀ q ∈ R2, q ∈ T ∧ J q ≠ 0 ∧ J q ≠ 1 ∧ J q ≠ 2 := fun q hq =>
    ⟨(mR1 q (Finset.mem_filter.mp hq).1).1, (mR1 q (Finset.mem_filter.mp hq).1).2.1,
      (mR1 q (Finset.mem_filter.mp hq).1).2.2, (Finset.mem_filter.mp hq).2⟩
  have mT3 : ∀ q ∈ T3, q ∈ T ∧ J q = 3 := fun q hq =>
    ⟨(mR2 q (Finset.mem_filter.mp hq).1).1, (Finset.mem_filter.mp hq).2⟩
  have mT4 : ∀ q ∈ T4, q ∈ T ∧ 4 ≤ J q := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    obtain ⟨h3, h4, h5, h6⟩ := mR2 q h1
    exact ⟨h3, by omega⟩
  have e : ∏ q ∈ T, f q = (∏ q ∈ T0, f q) * ((∏ q ∈ T1, f q) * ((∏ q ∈ T2, f q) *
      ((∏ q ∈ T3, f q) * ∏ q ∈ T4, f q))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun q => J q = 0),
      ← Finset.prod_filter_mul_prod_filter_not R0 (fun q => J q = 1),
      ← Finset.prod_filter_mul_prod_filter_not R1 (fun q => J q = 2),
      ← Finset.prod_filter_mul_prod_filter_not R2 (fun q => J q = 3)]
  have b0 : ∏ q ∈ T0, f q ≤ 2147483648 / 2147483644 := by
    have h := tail_bound T0.card T0 2147483647 rfl (by norm_num)
      (fun q hq => by
        obtain ⟨hqT, hJ⟩ := mT0 q hq
        obtain ⟨he, hk, hc⟩ := hT q hqT
        have hk31 : 31 ≤ K q := by omega
        have : 2 ^ 31 ≤ 2 ^ K q := Nat.pow_le_pow_right (by norm_num) hk31
        rw [hJ, pow_zero, mul_one] at he
        omega)
      (fun q hq q' hq' hlt => by
        obtain ⟨hqT, hJ⟩ := mT0 q hq
        obtain ⟨hqT', hJ'⟩ := mT0 q' hq'
        have he := (hT q hqT).1
        have he' := (hT q' hqT').1
        rw [hJ, pow_zero, mul_one] at he
        rw [hJ', pow_zero, mul_one] at he'
        have hkk : K q < K q' := by
          by_contra hcon
          have : 2 ^ K q' ≤ 2 ^ K q := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (K q + 1) ≤ 2 ^ K q' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine h.trans (le_of_eq ?_)
    norm_num
  have b1 : ∏ q ∈ T1, f q ≤ 139264 / 139262 := by
    have h := fiber_bound (u := 139264) (by norm_num) T1 (fun q hq => by
      obtain ⟨hqT, hJ⟩ := mT1 q hq
      obtain ⟨he, hk, hc⟩ := hT q hqT
      have hk14 : 14 ≤ K q := by omega
      refine ⟨K q - 13, by omega, ?_⟩
      rw [he, hJ]
      obtain ⟨t, ht⟩ : ∃ t, K q = t + 13 := ⟨K q - 13, by omega⟩
      rw [ht, Nat.add_sub_cancel, pow_add]
      ring)
    exact h.trans (le_of_eq (by norm_num))
  have b2 : ∏ q ∈ T2, f q ≤ 147968 / 147966 := by
    have h := fiber_bound (u := 147968) (by norm_num) T2 (fun q hq => by
      obtain ⟨hqT, hJ⟩ := mT2 q hq
      obtain ⟨he, hk, hc⟩ := hT q hqT
      have hk10 : 10 ≤ K q := by omega
      refine ⟨K q - 9, by omega, ?_⟩
      rw [he, hJ]
      obtain ⟨t, ht⟩ : ∃ t, K q = t + 9 := ⟨K q - 9, by omega⟩
      rw [ht, Nat.add_sub_cancel, pow_add]
      ring)
    exact h.trans (le_of_eq (by norm_num))
  have b3 : ∏ q ∈ T3, f q ≤ 157216 / 157214 := by
    have h := fiber_bound (u := 157216) (by norm_num) T3 (fun q hq => by
      obtain ⟨hqT, hJ⟩ := mT3 q hq
      obtain ⟨he, hk, hc⟩ := hT q hqT
      have hk6 : 6 ≤ K q := by omega
      refine ⟨K q - 5, by omega, ?_⟩
      rw [he, hJ]
      obtain ⟨t, ht⟩ : ∃ t, K q = t + 5 := ⟨K q - 5, by omega⟩
      rw [ht, Nat.add_sub_cancel, pow_add]
      ring)
    exact h.trans (le_of_eq (by norm_num))
  have b4 : ∏ q ∈ T4, f q ≤ 83521 / 83518 := by
    have h := zleaf_bound (z := 17) (by norm_num) 4 (by norm_num) T4 (fun q hq => by
      obtain ⟨hqT, hJ⟩ := mT4 q hq
      obtain ⟨he, hk, hc⟩ := hT q hqT
      exact ⟨K q, J q, hk, hJ, he⟩)
    exact h.trans (le_of_eq (by norm_num))
  have s0 : T0 ⊆ T := fun q hq => (mT0 q hq).1
  have s1 : T1 ⊆ T := fun q hq => (mT1 q hq).1
  have s2 : T2 ⊆ T := fun q hq => (mT2 q hq).1
  have s3 : T3 ⊆ T := fun q hq => (mT3 q hq).1
  have s4 : T4 ⊆ T := fun q hq => (mT4 q hq).1
  rw [e]
  refine mul_le_mul b0 (mul_le_mul b1 (mul_le_mul b2 (mul_le_mul b3 b4 (hnn _ s4) (by norm_num))
    (mul_nonneg (hnn _ s3) (hnn _ s4)) (by norm_num))
    (mul_nonneg (hnn _ s2) (mul_nonneg (hnn _ s3) (hnn _ s4))) (by norm_num))
    (mul_nonneg (hnn _ s1) (mul_nonneg (hnn _ s2) (mul_nonneg (hnn _ s3) (hnn _ s4)))) (by norm_num)

private theorem enum61 {q : ℕ} (hq : q.Prime) (i j : ℕ) (h : q + 1 = 61 * 2 ^ i * 17 ^ j)
    (hlt : q + 1 < 2 * 61 * 61) : q = 487 ∨ q = 1951 := by
  have h1 : 2 ^ i * 17 ^ j < 2 * 61 := by
    have : 61 * (2 ^ i * 17 ^ j) < 61 * (2 * 61) := by rw [← mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have ha : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hb : 1 ≤ 17 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hj : j < 2 := by
    by_contra hj
    have := Nat.mul_le_mul ha (Nat.pow_le_pow_right (by norm_num : 0 < 17) (by omega : 2 ≤ j))
    omega
  have hi : i < 7 := by
    by_contra hi
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 7 ≤ i)) hb
    omega
  have hq' : q = 61 * 2 ^ i * 17 ^ j - 1 := by omega
  subst hq'
  interval_cases j <;> interval_cases i <;> first | (norm_num at h1; done) | (norm_num at hq; done) | norm_num

private theorem enum67 {q : ℕ} (hq : q.Prime) (i j : ℕ) (h : q + 1 = 67 * 2 ^ i * 17 ^ j)
    (hlt : q + 1 < 2 * 67 * 67) : q = 2143 := by
  have h1 : 2 ^ i * 17 ^ j < 2 * 67 := by
    have : 67 * (2 ^ i * 17 ^ j) < 67 * (2 * 67) := by rw [← mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have ha : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hb : 1 ≤ 17 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hj : j < 2 := by
    by_contra hj
    have := Nat.mul_le_mul ha (Nat.pow_le_pow_right (by norm_num : 0 < 17) (by omega : 2 ≤ j))
    omega
  have hi : i < 8 := by
    by_contra hi
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 8 ≤ i)) hb
    omega
  have hq' : q = 67 * 2 ^ i * 17 ^ j - 1 := by omega
  subst hq'
  interval_cases j <;> interval_cases i <;> first | (norm_num at h1; done) | (norm_num at hq; done) | norm_num

private theorem enum127 {q : ℕ} (hq : q.Prime) (i j : ℕ) (h : q + 1 = 127 * 2 ^ i * 17 ^ j)
    (hlt : q + 1 < 2 * 127 * 127) : False := by
  have h1 : 2 ^ i * 17 ^ j < 2 * 127 := by
    have : 127 * (2 ^ i * 17 ^ j) < 127 * (2 * 127) := by rw [← mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have ha : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hb : 1 ≤ 17 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hj : j < 2 := by
    by_contra hj
    have := Nat.mul_le_mul ha (Nat.pow_le_pow_right (by norm_num : 0 < 17) (by omega : 2 ≤ j))
    omega
  have hi : i < 8 := by
    by_contra hi
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 8 ≤ i)) hb
    omega
  have hq' : q = 127 * 2 ^ i * 17 ^ j - 1 := by omega
  subst hq'
  interval_cases j <;> interval_cases i <;> first | (norm_num at h1; done) | (norm_num at hq; done) | norm_num

private theorem enum139 {q : ℕ} (hq : q.Prime) (i j : ℕ) (h : q + 1 = 139 * 2 ^ i * 17 ^ j)
    (hlt : q + 1 < 2 * 139 * 139) : q = 277 ∨ q = 4447 ∨ q = 17791 := by
  have h1 : 2 ^ i * 17 ^ j < 2 * 139 := by
    have : 139 * (2 ^ i * 17 ^ j) < 139 * (2 * 139) := by rw [← mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have ha : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hb : 1 ≤ 17 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hj : j < 2 := by
    by_contra hj
    have := Nat.mul_le_mul ha (Nat.pow_le_pow_right (by norm_num : 0 < 17) (by omega : 2 ≤ j))
    omega
  have hi : i < 9 := by
    by_contra hi
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 9 ≤ i)) hb
    omega
  have hq' : q = 139 * 2 ^ i * 17 ^ j - 1 := by omega
  subst hq'
  interval_cases j <;> interval_cases i <;> first | (norm_num at h1; done) | (norm_num at hq; done) | norm_num

private theorem enum277 {q : ℕ} (hq : q.Prime) (i j : ℕ) (h : q + 1 = 277 * 2 ^ i * 17 ^ j)
    (hlt : q + 1 < 2 * 277 * 277) : q = 8863 := by
  have h1 : 2 ^ i * 17 ^ j < 2 * 277 := by
    have : 277 * (2 ^ i * 17 ^ j) < 277 * (2 * 277) := by rw [← mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have ha : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hb : 1 ≤ 17 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hj : j < 3 := by
    by_contra hj
    have := Nat.mul_le_mul ha (Nat.pow_le_pow_right (by norm_num : 0 < 17) (by omega : 3 ≤ j))
    omega
  have hi : i < 10 := by
    by_contra hi
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 10 ≤ i)) hb
    omega
  have hq' : q = 277 * 2 ^ i * 17 ^ j - 1 := by omega
  subst hq'
  interval_cases j <;> interval_cases i <;> first | (norm_num at h1; done) | (norm_num at hq; done) | norm_num

private theorem enum487 {q : ℕ} (hq : q.Prime) (i j : ℕ) (h : q + 1 = 487 * 2 ^ i * 17 ^ j)
    (hlt : q + 1 < 2 * 487 * 487) : q = 15583 := by
  have h1 : 2 ^ i * 17 ^ j < 2 * 487 := by
    have : 487 * (2 ^ i * 17 ^ j) < 487 * (2 * 487) := by rw [← mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have ha : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hb : 1 ≤ 17 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hj : j < 3 := by
    by_contra hj
    have := Nat.mul_le_mul ha (Nat.pow_le_pow_right (by norm_num : 0 < 17) (by omega : 3 ≤ j))
    omega
  have hi : i < 10 := by
    by_contra hi
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 10 ≤ i)) hb
    omega
  have hq' : q = 487 * 2 ^ i * 17 ^ j - 1 := by omega
  subst hq'
  interval_cases j <;> interval_cases i <;> first | (norm_num at h1; done) | (norm_num at hq; done) | norm_num

private theorem enum577 {q : ℕ} (hq : q.Prime) (i j : ℕ) (h : q + 1 = 577 * 2 ^ i * 17 ^ j)
    (hlt : q + 1 < 2 * 577 * 577) : q = 1153 ∨ q = 156943 := by
  have h1 : 2 ^ i * 17 ^ j < 2 * 577 := by
    have : 577 * (2 ^ i * 17 ^ j) < 577 * (2 * 577) := by rw [← mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have ha : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hb : 1 ≤ 17 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hj : j < 3 := by
    by_contra hj
    have := Nat.mul_le_mul ha (Nat.pow_le_pow_right (by norm_num : 0 < 17) (by omega : 3 ≤ j))
    omega
  have hi : i < 11 := by
    by_contra hi
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 11 ≤ i)) hb
    omega
  have hq' : q = 577 * 2 ^ i * 17 ^ j - 1 := by omega
  subst hq'
  interval_cases j <;> interval_cases i <;> first | (norm_num at h1; done) | (norm_num at hq; done) | norm_num

private theorem enum1087 {q : ℕ} (hq : q.Prime) (i j : ℕ) (h : q + 1 = 1087 * 2 ^ i * 17 ^ j)
    (hlt : q + 1 < 2 * 1087 * 1087) : q = 295663 := by
  have h1 : 2 ^ i * 17 ^ j < 2 * 1087 := by
    have : 1087 * (2 ^ i * 17 ^ j) < 1087 * (2 * 1087) := by rw [← mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have ha : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hb : 1 ≤ 17 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hj : j < 3 := by
    by_contra hj
    have := Nat.mul_le_mul ha (Nat.pow_le_pow_right (by norm_num : 0 < 17) (by omega : 3 ≤ j))
    omega
  have hi : i < 12 := by
    by_contra hi
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 12 ≤ i)) hb
    omega
  have hq' : q = 1087 * 2 ^ i * 17 ^ j - 1 := by omega
  subst hq'
  interval_cases j <;> interval_cases i <;> first | (norm_num at h1; done) | (norm_num at hq; done) | norm_num

private theorem enum1153 {q : ℕ} (hq : q.Prime) (i j : ℕ) (h : q + 1 = 1153 * 2 ^ i * 17 ^ j)
    (hlt : q + 1 < 2 * 1153 * 1153) : q = 147583 ∨ q = 666433 ∨ q = 2361343 := by
  have h1 : 2 ^ i * 17 ^ j < 2 * 1153 := by
    have : 1153 * (2 ^ i * 17 ^ j) < 1153 * (2 * 1153) := by rw [← mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have ha : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hb : 1 ≤ 17 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hj : j < 3 := by
    by_contra hj
    have := Nat.mul_le_mul ha (Nat.pow_le_pow_right (by norm_num : 0 < 17) (by omega : 3 ≤ j))
    omega
  have hi : i < 12 := by
    by_contra hi
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 12 ≤ i)) hb
    omega
  have hq' : q = 1153 * 2 ^ i * 17 ^ j - 1 := by omega
  subst hq'
  interval_cases j <;> interval_cases i <;> first | (norm_num at h1; done) | (norm_num at hq; done) | norm_num

private theorem enum2143 {q : ℕ} (hq : q.Prime) (i j : ℕ) (h : q + 1 = 2143 * 2 ^ i * 17 ^ j)
    (hlt : q + 1 < 2 * 2143 * 2143) : q = 145723 ∨ q = 2331583 := by
  have h1 : 2 ^ i * 17 ^ j < 2 * 2143 := by
    have : 2143 * (2 ^ i * 17 ^ j) < 2143 * (2 * 2143) := by rw [← mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have ha : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hb : 1 ≤ 17 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hj : j < 3 := by
    by_contra hj
    have := Nat.mul_le_mul ha (Nat.pow_le_pow_right (by norm_num : 0 < 17) (by omega : 3 ≤ j))
    omega
  have hi : i < 13 := by
    by_contra hi
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 13 ≤ i)) hb
    omega
  have hq' : q = 2143 * 2 ^ i * 17 ^ j - 1 := by omega
  subst hq'
  interval_cases j <;> interval_cases i <;> first | (norm_num at h1; done) | (norm_num at hq; done) | norm_num

private theorem enum31 {q : ℕ} (hq : q.Prime) (i j : ℕ) (h : q + 1 = 31 * 2 ^ i * 17 ^ j)
    (hlt : q + 1 < 2 * 31 * 31) : q = 61 ∨ q = 991 := by
  have h1 : 2 ^ i * 17 ^ j < 2 * 31 := by
    have : 31 * (2 ^ i * 17 ^ j) < 31 * (2 * 31) := by rw [← mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have ha : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hb : 1 ≤ 17 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hj : j < 2 := by
    by_contra hj
    have := Nat.mul_le_mul ha (Nat.pow_le_pow_right (by norm_num : 0 < 17) (by omega : 2 ≤ j))
    omega
  have hi : i < 6 := by
    by_contra hi
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 6 ≤ i)) hb
    omega
  have hq' : q = 31 * 2 ^ i * 17 ^ j - 1 := by omega
  subst hq'
  interval_cases j <;> interval_cases i <;> first | (norm_num at h1; done) | (norm_num at hq; done) | norm_num

set_option maxHeartbeats 4000000 in
private theorem core {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (he : 4 ≤ e) (h5P : 5 ∈ P) (h139P : 139 ∈ P) {x : ℕ}
    (hx : x = 31 ∨ x = 61 ∨ x = 67 ∨ x = 127 ∨ x = 271) (hxP : x ∉ P) : False := by
  have hz : Nat.Prime 17 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, F3, -, -, -, -, -⟩ := facts hP hK E
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    F3 3 Nat.prime_three (by decide) (by simp) p hp 5 h5P hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 139 := fun p hp hd =>
    F3 5 (by norm_num) (by decide) (by simp) p hp 139 h139P hd (by norm_num)
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 139 := fun p hp hd =>
    F3 7 (by norm_num) (by decide) (by simp) p hp 139 h139P hd (by norm_num)
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ y : ℕ, β y =
      if y = 3 then ((1 + 1 / (3:ℚ)) * ((1 + 1 / (5:ℚ)) * ((1 + 1 / (139:ℚ)) * ((1 + 1 / (277:ℚ)) * (((8863:ℚ) + 1) / ((8863:ℚ) - 1))))))
      else if y = 5 then ((1 + 1 / (5:ℚ)) * ((1 + 1 / (139:ℚ)) * ((1 + 1 / (277:ℚ)) * (((8863:ℚ) + 1) / ((8863:ℚ) - 1)))))
      else if y = 7 then (8 / 7 : ℚ)
      else if y = 31 then (if 61 ∈ P then ((1 + 1 / (31:ℚ)) * ((1 + 1 / (61:ℚ)) * ((1 + 1 / (487:ℚ)) * (((15583:ℚ) + 1) / ((15583:ℚ) - 1))))) else ((1 + 1 / (31:ℚ)) * (((991:ℚ) + 1) / ((991:ℚ) - 1))))
      else if y = 61 then ((1 + 1 / (61:ℚ)) * ((1 + 1 / (487:ℚ)) * (((15583:ℚ) + 1) / ((15583:ℚ) - 1))))
      else if y = 67 then ((1 + 1 / (67:ℚ)) * ((1 + 1 / (2143:ℚ)) * (((145723:ℚ) + 1) / ((145723:ℚ) - 1))))
      else if y = 127 then ((1 + 1 / (127:ℚ)) * (((32257:ℚ) + 1) / ((32257:ℚ) - 1)))
      else if y = 139 then ((1 + 1 / (139:ℚ)) * ((1 + 1 / (277:ℚ)) * (((8863:ℚ) + 1) / ((8863:ℚ) - 1))))
      else if y = 277 then ((1 + 1 / (277:ℚ)) * (((8863:ℚ) + 1) / ((8863:ℚ) - 1)))
      else if y = 487 then ((1 + 1 / (487:ℚ)) * (((15583:ℚ) + 1) / ((15583:ℚ) - 1)))
      else if y = 577 then ((1 + 1 / (577:ℚ)) * ((1 + 1 / (1153:ℚ)) * (((147583:ℚ) + 1) / ((147583:ℚ) - 1))))
      else if y = 1087 then ((1 + 1 / (1087:ℚ)) * (((295663:ℚ) + 1) / ((295663:ℚ) - 1)))
      else if y = 1153 then ((1 + 1 / (1153:ℚ)) * (((147583:ℚ) + 1) / ((147583:ℚ) - 1)))
      else if y = 2143 then ((1 + 1 / (2143:ℚ)) * (((145723:ℚ) + 1) / ((145723:ℚ) - 1)))
      else ((y : ℚ) + 1) / ((y : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = ((1 + 1 / (3:ℚ)) * ((1 + 1 / (5:ℚ)) * ((1 + 1 / (139:ℚ)) * ((1 + 1 / (277:ℚ)) * (((8863:ℚ) + 1) / ((8863:ℚ) - 1)))))) := by rw [hβ]; norm_num
  have b5 : β 5 = ((1 + 1 / (5:ℚ)) * ((1 + 1 / (139:ℚ)) * ((1 + 1 / (277:ℚ)) * (((8863:ℚ) + 1) / ((8863:ℚ) - 1))))) := by rw [hβ]; norm_num
  have b7 : β 7 = (8 / 7 : ℚ) := by rw [hβ]; norm_num
  have b31a : 61 ∈ P → β 31 = ((1 + 1 / (31:ℚ)) * ((1 + 1 / (61:ℚ)) * ((1 + 1 / (487:ℚ)) * (((15583:ℚ) + 1) / ((15583:ℚ) - 1))))) := fun h => by rw [hβ]; simp only [if_pos h]; norm_num
  have b31b : 61 ∉ P → β 31 = ((1 + 1 / (31:ℚ)) * (((991:ℚ) + 1) / ((991:ℚ) - 1))) := fun h => by rw [hβ]; simp only [if_neg h]; norm_num
  have b61 : β 61 = ((1 + 1 / (61:ℚ)) * ((1 + 1 / (487:ℚ)) * (((15583:ℚ) + 1) / ((15583:ℚ) - 1)))) := by rw [hβ]; norm_num
  have b67 : β 67 = ((1 + 1 / (67:ℚ)) * ((1 + 1 / (2143:ℚ)) * (((145723:ℚ) + 1) / ((145723:ℚ) - 1)))) := by rw [hβ]; norm_num
  have b127 : β 127 = ((1 + 1 / (127:ℚ)) * (((32257:ℚ) + 1) / ((32257:ℚ) - 1))) := by rw [hβ]; norm_num
  have b139 : β 139 = ((1 + 1 / (139:ℚ)) * ((1 + 1 / (277:ℚ)) * (((8863:ℚ) + 1) / ((8863:ℚ) - 1)))) := by rw [hβ]; norm_num
  have b277 : β 277 = ((1 + 1 / (277:ℚ)) * (((8863:ℚ) + 1) / ((8863:ℚ) - 1))) := by rw [hβ]; norm_num
  have b487 : β 487 = ((1 + 1 / (487:ℚ)) * (((15583:ℚ) + 1) / ((15583:ℚ) - 1))) := by rw [hβ]; norm_num
  have b577 : β 577 = ((1 + 1 / (577:ℚ)) * ((1 + 1 / (1153:ℚ)) * (((147583:ℚ) + 1) / ((147583:ℚ) - 1)))) := by rw [hβ]; norm_num
  have b1087 : β 1087 = ((1 + 1 / (1087:ℚ)) * (((295663:ℚ) + 1) / ((295663:ℚ) - 1))) := by rw [hβ]; norm_num
  have b1153 : β 1153 = ((1 + 1 / (1153:ℚ)) * (((147583:ℚ) + 1) / ((147583:ℚ) - 1))) := by rw [hβ]; norm_num
  have b2143 : β 2143 = ((1 + 1 / (2143:ℚ)) * (((145723:ℚ) + 1) / ((145723:ℚ) - 1))) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (((8191:ℚ) + 1) / ((8191:ℚ) - 1)) := by rw [hβ]; norm_num
  have b131071 : β 131071 = (((131071:ℚ) + 1) / ((131071:ℚ) - 1)) := by rw [hβ]; norm_num
  have b524287 : β 524287 = (((524287:ℚ) + 1) / ((524287:ℚ) - 1)) := by rw [hβ]; norm_num
  have b271 : β 271 = (((271:ℚ) + 1) / ((271:ℚ) - 1)) := by rw [hβ]; norm_num
  have b2311 : β 2311 = (((2311:ℚ) + 1) / ((2311:ℚ) - 1)) := by rw [hβ]; norm_num
  have b78607 : β 78607 = (((78607:ℚ) + 1) / ((78607:ℚ) - 1)) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, ¬ c = 3 → ¬ c = 5 → ¬ c = 7 → ¬ c = 31 → ¬ c = 61 → ¬ c = 67 → ¬ c = 127 → ¬ c = 139 → ¬ c = 277 → ¬ c = 487 → ¬ c = 577 → ¬ c = 1087 → ¬ c = 1153 → ¬ c = 2143 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
    intro c e3 e5 e7 e31 e61 e67 e127 e139 e277 e487 e577 e1087 e1153 e2143
    rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e31, if_neg e61, if_neg e67, if_neg e127, if_neg e139, if_neg e277, if_neg e487, if_neg e577, if_neg e1087, if_neg e1153, if_neg e2143]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31
      by_cases h61 : 61 ∈ P
      · rw [b31a h61]; norm_num
      · rw [b31b h61]; norm_num
    by_cases e61 : p = 61
    · subst e61; rw [b61]; norm_num
    by_cases e67 : p = 67
    · subst e67; rw [b67]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases e139 : p = 139
    · subst e139; rw [b139]; norm_num
    by_cases e277 : p = 277
    · subst e277; rw [b277]; norm_num
    by_cases e487 : p = 487
    · subst e487; rw [b487]; norm_num
    by_cases e577 : p = 577
    · subst e577; rw [b577]; norm_num
    by_cases e1087 : p = 1087
    · subst e1087; rw [b1087]; norm_num
    by_cases e1153 : p = 1153
    · subst e1153; rw [b1153]; norm_num
    by_cases e2143 : p = 2143
    · subst e2143; rw [b2143]; norm_num
    rw [bd p e3 e5 e7 e31 e61 e67 e127 e139 e277 e487 e577 e1087 e1153 e2143]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ q ∈ P, ∀ c ∈ P, c ∣ q + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({17} : Finset ℕ) → c' ∣ q + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β q ≤ β c := by
    intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl := T5 q hq hd
      rw [b5, b139]; norm_num
    by_cases e7 : c = 7
    · subst e7
      obtain rfl := T7 q hq hd
      exact absurd (hmin 5 (by norm_num) (by norm_num) (by simp) (by norm_num)) (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      by_cases h61 : 61 ∈ P
      · have hqp := hP q hq
        have key : β q ≤ ((1 + 1 / (61:ℚ)) * ((1 + 1 / (487:ℚ)) * (((15583:ℚ) + 1) / ((15583:ℚ) - 1)))) := by
          rcases pred_form (by norm_num) (by norm_num) hqp.1 hqp.2 hd hmin with ⟨i, j, hij⟩ | hbig
          · by_cases hlt : q + 1 < 2 * 31 * 31
            · rcases enum31 hqp.1 i j hij hlt with rfl | rfl
              · exact (le_of_eq b61).trans (by norm_num)
              · exact (hB _ hq).2.trans (by norm_num)
            · exact (hB q hq).2.trans ((B_anti (a := 1921) (by norm_num) (by omega)).trans (by norm_num))
          · exact (hB q hq).2.trans ((B_anti (a := 1921) (by norm_num) (by omega)).trans (by norm_num))
        rw [b31a h61]
        push_cast
        exact mul_le_mul_of_nonneg_left key (by positivity)
      · have hqp := hP q hq
        have key : β q ≤ (((991:ℚ) + 1) / ((991:ℚ) - 1)) := by
          rcases pred_form (by norm_num) (by norm_num) hqp.1 hqp.2 hd hmin with ⟨i, j, hij⟩ | hbig
          · by_cases hlt : q + 1 < 2 * 31 * 31
            · rcases enum31 hqp.1 i j hij hlt with rfl | rfl
              · exact absurd hq h61
              · exact (hB _ hq).2.trans (by norm_num)
            · exact (hB q hq).2.trans ((B_anti (a := 1921) (by norm_num) (by omega)).trans (by norm_num))
          · exact (hB q hq).2.trans ((B_anti (a := 1921) (by norm_num) (by omega)).trans (by norm_num))
        rw [b31b h61]
        push_cast
        exact mul_le_mul_of_nonneg_left key (by positivity)
    by_cases e61 : c = 61
    · subst e61
      have hqp := hP q hq
      have key : β q ≤ ((1 + 1 / (487:ℚ)) * (((15583:ℚ) + 1) / ((15583:ℚ) - 1))) := by
        rcases pred_form (by norm_num) (by norm_num) hqp.1 hqp.2 hd hmin with ⟨i, j, hij⟩ | hbig
        · by_cases hlt : q + 1 < 2 * 61 * 61
          · rcases enum61 hqp.1 i j hij hlt with rfl | rfl
            · exact (le_of_eq b487).trans (by norm_num)
            · exact (hB _ hq).2.trans (by norm_num)
          · exact (hB q hq).2.trans ((B_anti (a := 7441) (by norm_num) (by omega)).trans (by norm_num))
        · exact (hB q hq).2.trans ((B_anti (a := 7441) (by norm_num) (by omega)).trans (by norm_num))
      rw [b61]
      push_cast
      exact mul_le_mul_of_nonneg_left key (by positivity)
    by_cases e67 : c = 67
    · subst e67
      have hqp := hP q hq
      have key : β q ≤ ((1 + 1 / (2143:ℚ)) * (((145723:ℚ) + 1) / ((145723:ℚ) - 1))) := by
        rcases pred_form (by norm_num) (by norm_num) hqp.1 hqp.2 hd hmin with ⟨i, j, hij⟩ | hbig
        · by_cases hlt : q + 1 < 2 * 67 * 67
          · rcases enum67 hqp.1 i j hij hlt with rfl
            · exact (le_of_eq b2143).trans (by norm_num)
          · exact (hB q hq).2.trans ((B_anti (a := 8977) (by norm_num) (by omega)).trans (by norm_num))
        · exact (hB q hq).2.trans ((B_anti (a := 8977) (by norm_num) (by omega)).trans (by norm_num))
      rw [b67]
      push_cast
      exact mul_le_mul_of_nonneg_left key (by positivity)
    by_cases e127 : c = 127
    · subst e127
      have hqp := hP q hq
      have key : β q ≤ (((32257:ℚ) + 1) / ((32257:ℚ) - 1)) := by
        rcases pred_form (by norm_num) (by norm_num) hqp.1 hqp.2 hd hmin with ⟨i, j, hij⟩ | hbig
        · by_cases hlt : q + 1 < 2 * 127 * 127
          · exact (enum127 hqp.1 i j hij hlt).elim
          · exact (hB q hq).2.trans ((B_anti (a := 32257) (by norm_num) (by omega)).trans (by norm_num))
        · exact (hB q hq).2.trans ((B_anti (a := 32257) (by norm_num) (by omega)).trans (by norm_num))
      rw [b127]
      push_cast
      exact mul_le_mul_of_nonneg_left key (by positivity)
    by_cases e139 : c = 139
    · subst e139
      have hqp := hP q hq
      have key : β q ≤ ((1 + 1 / (277:ℚ)) * (((8863:ℚ) + 1) / ((8863:ℚ) - 1))) := by
        rcases pred_form (by norm_num) (by norm_num) hqp.1 hqp.2 hd hmin with ⟨i, j, hij⟩ | hbig
        · by_cases hlt : q + 1 < 2 * 139 * 139
          · rcases enum139 hqp.1 i j hij hlt with rfl | rfl | rfl
            · exact (le_of_eq b277).trans (by norm_num)
            · exact (hB _ hq).2.trans (by norm_num)
            · exact (hB _ hq).2.trans (by norm_num)
          · exact (hB q hq).2.trans ((B_anti (a := 38641) (by norm_num) (by omega)).trans (by norm_num))
        · exact (hB q hq).2.trans ((B_anti (a := 38641) (by norm_num) (by omega)).trans (by norm_num))
      rw [b139]
      push_cast
      exact mul_le_mul_of_nonneg_left key (by positivity)
    by_cases e277 : c = 277
    · subst e277
      have hqp := hP q hq
      have key : β q ≤ (((8863:ℚ) + 1) / ((8863:ℚ) - 1)) := by
        rcases pred_form (by norm_num) (by norm_num) hqp.1 hqp.2 hd hmin with ⟨i, j, hij⟩ | hbig
        · by_cases hlt : q + 1 < 2 * 277 * 277
          · rcases enum277 hqp.1 i j hij hlt with rfl
            · exact (hB _ hq).2.trans (by norm_num)
          · exact (hB q hq).2.trans ((B_anti (a := 153457) (by norm_num) (by omega)).trans (by norm_num))
        · exact (hB q hq).2.trans ((B_anti (a := 153457) (by norm_num) (by omega)).trans (by norm_num))
      rw [b277]
      push_cast
      exact mul_le_mul_of_nonneg_left key (by positivity)
    by_cases e487 : c = 487
    · subst e487
      have hqp := hP q hq
      have key : β q ≤ (((15583:ℚ) + 1) / ((15583:ℚ) - 1)) := by
        rcases pred_form (by norm_num) (by norm_num) hqp.1 hqp.2 hd hmin with ⟨i, j, hij⟩ | hbig
        · by_cases hlt : q + 1 < 2 * 487 * 487
          · rcases enum487 hqp.1 i j hij hlt with rfl
            · exact (hB _ hq).2.trans (by norm_num)
          · exact (hB q hq).2.trans ((B_anti (a := 474337) (by norm_num) (by omega)).trans (by norm_num))
        · exact (hB q hq).2.trans ((B_anti (a := 474337) (by norm_num) (by omega)).trans (by norm_num))
      rw [b487]
      push_cast
      exact mul_le_mul_of_nonneg_left key (by positivity)
    by_cases e577 : c = 577
    · subst e577
      have hqp := hP q hq
      have key : β q ≤ ((1 + 1 / (1153:ℚ)) * (((147583:ℚ) + 1) / ((147583:ℚ) - 1))) := by
        rcases pred_form (by norm_num) (by norm_num) hqp.1 hqp.2 hd hmin with ⟨i, j, hij⟩ | hbig
        · by_cases hlt : q + 1 < 2 * 577 * 577
          · rcases enum577 hqp.1 i j hij hlt with rfl | rfl
            · exact (le_of_eq b1153).trans (by norm_num)
            · exact (hB _ hq).2.trans (by norm_num)
          · exact (hB q hq).2.trans ((B_anti (a := 665857) (by norm_num) (by omega)).trans (by norm_num))
        · exact (hB q hq).2.trans ((B_anti (a := 665857) (by norm_num) (by omega)).trans (by norm_num))
      rw [b577]
      push_cast
      exact mul_le_mul_of_nonneg_left key (by positivity)
    by_cases e1087 : c = 1087
    · subst e1087
      have hqp := hP q hq
      have key : β q ≤ (((295663:ℚ) + 1) / ((295663:ℚ) - 1)) := by
        rcases pred_form (by norm_num) (by norm_num) hqp.1 hqp.2 hd hmin with ⟨i, j, hij⟩ | hbig
        · by_cases hlt : q + 1 < 2 * 1087 * 1087
          · rcases enum1087 hqp.1 i j hij hlt with rfl
            · exact (hB _ hq).2.trans (by norm_num)
          · exact (hB q hq).2.trans ((B_anti (a := 2363137) (by norm_num) (by omega)).trans (by norm_num))
        · exact (hB q hq).2.trans ((B_anti (a := 2363137) (by norm_num) (by omega)).trans (by norm_num))
      rw [b1087]
      push_cast
      exact mul_le_mul_of_nonneg_left key (by positivity)
    by_cases e1153 : c = 1153
    · subst e1153
      have hqp := hP q hq
      have key : β q ≤ (((147583:ℚ) + 1) / ((147583:ℚ) - 1)) := by
        rcases pred_form (by norm_num) (by norm_num) hqp.1 hqp.2 hd hmin with ⟨i, j, hij⟩ | hbig
        · by_cases hlt : q + 1 < 2 * 1153 * 1153
          · rcases enum1153 hqp.1 i j hij hlt with rfl | rfl | rfl
            · exact (hB _ hq).2.trans (by norm_num)
            · exact (hB _ hq).2.trans (by norm_num)
            · exact (hB _ hq).2.trans (by norm_num)
          · exact (hB q hq).2.trans ((B_anti (a := 2658817) (by norm_num) (by omega)).trans (by norm_num))
        · exact (hB q hq).2.trans ((B_anti (a := 2658817) (by norm_num) (by omega)).trans (by norm_num))
      rw [b1153]
      push_cast
      exact mul_le_mul_of_nonneg_left key (by positivity)
    by_cases e2143 : c = 2143
    · subst e2143
      have hqp := hP q hq
      have key : β q ≤ (((145723:ℚ) + 1) / ((145723:ℚ) - 1)) := by
        rcases pred_form (by norm_num) (by norm_num) hqp.1 hqp.2 hd hmin with ⟨i, j, hij⟩ | hbig
        · by_cases hlt : q + 1 < 2 * 2143 * 2143
          · rcases enum2143 hqp.1 i j hij hlt with rfl | rfl
            · exact (hB _ hq).2.trans (by norm_num)
            · exact (hB _ hq).2.trans (by norm_num)
          · exact (hB q hq).2.trans ((B_anti (a := 9184897) (by norm_num) (by omega)).trans (by norm_num))
        · exact (hB q hq).2.trans ((B_anti (a := 9184897) (by norm_num) (by omega)).trans (by norm_num))
      rw [b2143]
      push_cast
      exact mul_le_mul_of_nonneg_left key (by positivity)
    exact absurd (bd c e3 e5 e7 e31 e61 e67 e127 e139 e277 e487 e577 e1087 e1153 e2143) hne
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (pow_pos (by norm_num) e) E β hB h4
  have hform : ∀ q ∈ L, ∃ k j, q + 1 = 2 ^ k * 17 ^ j := fun q hq =>
    two_pow_mul_pow_of_odd_primes_eq (by omega)
      (fun c hc h2 hd => Finset.mem_singleton.mp (hLleaf q hq c hc h2 hd))
  choose! K J hKJ using hform
  have hpos : ∀ q ∈ L, 0 ≤ β q := fun q hq =>
    le_trans (by positivity) (hB q (hLP hq)).1
  have htail : ∏ q ∈ L.filter (fun q => q ∉ ({3, 7, 31, 127, 8191, 131071, 524287, 67, 271, 1087, 577, 2311, 78607} : Finset ℕ)), β q ≤ ((2147483648 / 2147483644) * ((139264 / 139262) * ((147968 / 147966) * ((157216 / 157214) * (83521 / 83518)))) : ℚ) := by
    refine le_trans (Finset.prod_le_prod (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
      (fun q hq => (hB q (hLP (Finset.mem_filter.mp hq).1)).2)) (tails _ K J ?_)
    intro q hq
    obtain ⟨hqL, hqS⟩ := Finset.mem_filter.mp hq
    have he := hKJ q hqL
    have hqp := hP q (hLP hqL)
    refine ⟨he, ?_, (leaf_class hqp.1 he).resolve_left hqS⟩
    by_contra hk
    have hk0 : K q = 0 := by omega
    rw [hk0, pow_zero, one_mul] at he
    obtain ⟨t, ht⟩ := (Odd.pow (by decide : Odd 17) : Odd (17 ^ J q))
    rcases hqp.1.eq_two_or_odd with h | h
    · exact hqp.2 h
    · omega
  have hsplit := Finset.prod_filter_mul_prod_filter_not L
    (fun q => q ∈ ({3, 7, 31, 127, 8191, 131071, 524287, 67, 271, 1087, 577, 2311, 78607} : Finset ℕ)) β
  have hge1 : ∀ y ∈ ({3, 7, 31, 127, 8191, 131071, 524287, 67, 271, 1087, 577, 2311, 78607} : Finset ℕ), 1 ≤ β y := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [b3]; norm_num
    · rw [b7]; norm_num
    · by_cases h61 : 61 ∈ P
      · rw [b31a h61]; norm_num
      · rw [b31b h61]; norm_num
    · rw [b127]; norm_num
    · rw [b8191]; norm_num
    · rw [b131071]; norm_num
    · rw [b524287]; norm_num
    · rw [b67]; norm_num
    · rw [b271]; norm_num
    · rw [b1087]; norm_num
    · rw [b577]; norm_num
    · rw [b2311]; norm_num
    · rw [b78607]; norm_num
  have h2m : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have hp20 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 20 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
    norm_num at hp20 ⊢; linarith
  have hKK : ((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ) ≤ (83522 : ℚ) / 83521 := by
    have hpow : (17 ^ 4 : ℕ) ≤ 17 ^ e := Nat.pow_le_pow_right (by norm_num) he
    have hpowq : ((17 ^ 4 : ℕ) : ℚ) ≤ ((17 ^ e : ℕ) : ℚ) := by exact_mod_cast hpow
    have hpos4 : (0 : ℚ) < ((17 ^ 4 : ℕ) : ℚ) := by norm_num
    have hval : ((17 ^ 4 : ℕ) : ℚ) = 83521 := by norm_num
    rw [div_le_div_iff₀ (lt_of_lt_of_le hpos4 hpowq) (by norm_num), Nat.cast_add, Nat.cast_one]
    linarith
  have h12 : (1 + 1 / (2 : ℚ) ^ m) * (((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ)) ≤
      (1048577 / 1048576 : ℚ) * ((83522 : ℚ) / 83521) :=
    mul_le_mul h2m hKK (by positivity) (by norm_num)
  have hfin : ∀ V : ℚ, ∏ q ∈ L.filter (fun q => q ∈ ({3, 7, 31, 127, 8191, 131071, 524287, 67, 271, 1087, 577, 2311, 78607} : Finset ℕ)), β q ≤ V →
      2 ≤ (1048577 / 1048576 : ℚ) * ((83522 : ℚ) / 83521) * (V * ((2147483648 / 2147483644) * ((139264 / 139262) * ((147968 / 147966) * ((157216 / 157214) * (83521 / 83518)))) : ℚ)) := by
    intro V hV
    have hV0 : 0 ≤ V := le_trans (Finset.prod_nonneg fun q hq => hpos q (Finset.mem_filter.mp hq).1) hV
    have hL : ∏ q ∈ L, β q ≤ V * ((2147483648 / 2147483644) * ((139264 / 139262) * ((147968 / 147966) * ((157216 / 157214) * (83521 / 83518)))) : ℚ) := by
      rw [← hsplit]
      exact mul_le_mul hV htail (Finset.prod_nonneg fun q hq => hpos q (Finset.mem_filter.mp hq).1) hV0
    have h1 := mul_le_mul h12 hL (Finset.prod_nonneg hpos) (by norm_num)
    push_cast at hmain h1 ⊢
    linarith
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have hsub : L.filter (fun q => q ∈ ({3, 7, 31, 127, 8191, 131071, 524287, 67, 271, 1087, 577, 2311, 78607} : Finset ℕ)) ⊆ ({3, 7, 127, 8191, 131071, 524287, 67, 271, 1087, 577, 2311, 78607} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hqS⟩ := Finset.mem_filter.mp hq
      have hne : q ≠ 31 := fun h => hxP (h ▸ hLP hqL)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqS ⊢
      omega
    have hsmall := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
      (fun y hy _ => hge1 y (by simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; omega))
    by_cases h61 : 61 ∈ P
    · have := hfin _ hsmall
      rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton] at this
      rw [b3, b7, b127, b8191, b131071, b524287, b67, b271, b1087, b577, b2311, b78607] at this
      norm_num at this
    · have := hfin _ hsmall
      rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton] at this
      rw [b3, b7, b127, b8191, b131071, b524287, b67, b271, b1087, b577, b2311, b78607] at this
      norm_num at this
  · have hsub : L.filter (fun q => q ∈ ({3, 7, 31, 127, 8191, 131071, 524287, 67, 271, 1087, 577, 2311, 78607} : Finset ℕ)) ⊆ ({3, 7, 31, 127, 8191, 131071, 524287, 67, 271, 1087, 577, 2311, 78607} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hqS⟩ := Finset.mem_filter.mp hq
      have hne : q ≠ 61 := fun h => hxP (h ▸ hLP hqL)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqS ⊢
      omega
    have hsmall := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
      (fun y hy _ => hge1 y (by simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; omega))
    have h61 : 61 ∉ P := hxP
    have := hfin _ hsmall
    rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton] at this
    rw [b3, b7, b31b h61, b127, b8191, b131071, b524287, b67, b271, b1087, b577, b2311, b78607] at this
    norm_num at this
  · have hsub : L.filter (fun q => q ∈ ({3, 7, 31, 127, 8191, 131071, 524287, 67, 271, 1087, 577, 2311, 78607} : Finset ℕ)) ⊆ ({3, 7, 31, 127, 8191, 131071, 524287, 271, 1087, 577, 2311, 78607} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hqS⟩ := Finset.mem_filter.mp hq
      have hne : q ≠ 67 := fun h => hxP (h ▸ hLP hqL)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqS ⊢
      omega
    have hsmall := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
      (fun y hy _ => hge1 y (by simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; omega))
    by_cases h61 : 61 ∈ P
    · have := hfin _ hsmall
      rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton] at this
      rw [b3, b7, b31a h61, b127, b8191, b131071, b524287, b271, b1087, b577, b2311, b78607] at this
      norm_num at this
    · have := hfin _ hsmall
      rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton] at this
      rw [b3, b7, b31b h61, b127, b8191, b131071, b524287, b271, b1087, b577, b2311, b78607] at this
      norm_num at this
  · have hsub : L.filter (fun q => q ∈ ({3, 7, 31, 127, 8191, 131071, 524287, 67, 271, 1087, 577, 2311, 78607} : Finset ℕ)) ⊆ ({3, 7, 31, 8191, 131071, 524287, 67, 271, 1087, 577, 2311, 78607} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hqS⟩ := Finset.mem_filter.mp hq
      have hne : q ≠ 127 := fun h => hxP (h ▸ hLP hqL)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqS ⊢
      omega
    have hsmall := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
      (fun y hy _ => hge1 y (by simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; omega))
    by_cases h61 : 61 ∈ P
    · have := hfin _ hsmall
      rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton] at this
      rw [b3, b7, b31a h61, b8191, b131071, b524287, b67, b271, b1087, b577, b2311, b78607] at this
      norm_num at this
    · have := hfin _ hsmall
      rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton] at this
      rw [b3, b7, b31b h61, b8191, b131071, b524287, b67, b271, b1087, b577, b2311, b78607] at this
      norm_num at this
  · have hsub : L.filter (fun q => q ∈ ({3, 7, 31, 127, 8191, 131071, 524287, 67, 271, 1087, 577, 2311, 78607} : Finset ℕ)) ⊆ ({3, 7, 31, 127, 8191, 131071, 524287, 67, 1087, 577, 2311, 78607} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hqS⟩ := Finset.mem_filter.mp hq
      have hne : q ≠ 271 := fun h => hxP (h ▸ hLP hqL)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqS ⊢
      omega
    have hsmall := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
      (fun y hy _ => hge1 y (by simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; omega))
    by_cases h61 : 61 ∈ P
    · have := hfin _ hsmall
      rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton] at this
      rw [b3, b7, b31a h61, b127, b8191, b131071, b524287, b67, b1087, b577, b2311, b78607] at this
      norm_num at this
    · have := hfin _ hsmall
      rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton] at this
      rw [b3, b7, b31b h61, b127, b8191, b131071, b524287, b67, b1087, b577, b2311, b78607] at this
      norm_num at this
end OMA.Leaf1052_R3H2R3H3R1H3R1H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one) in
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated) in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R1.H1 := by
  intro n hn hS h5n h4e h139 hm20 p hp
  by_contra hpn
  obtain ⟨hzn, hsim⟩ := simple_of_unique_repeated hn.2.ne' hS
  have hz : Nat.Prime 17 := by norm_num
  have hzpf : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by decide) hsim
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 17 :=
    (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 17).mpr rfl).2.2
  have he4 : 4 ≤ n.factorization 17 := by obtain ⟨k, hk⟩ := h4e; omega
  have memP : ∀ q, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n →
      q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)) :=
    fun q hq h2 h17 hd => Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hq, hd, hn.2.ne'⟩⟩, by simp [h17]⟩
  have h5P := memP 5 (by norm_num) (by norm_num) (by norm_num) h5n
  have h139P := memP 139 (by norm_num) (by norm_num) (by norm_num) h139
  have hx : p = 31 ∨ p = 61 ∨ p = 67 ∨ p = 127 ∨ p = 271 := by simpa using hp
  have hxP : p ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)) := fun h =>
    hpn (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  exact OMA.Leaf1052_R3H2R3H3R1H3R1H1.core hP E hm20 he4 h5P h139P hx hxP
