import FormalConjectures.OEIS.«193279»

/-! Adapted from the incumbent Left to Solve proof. The same divisor-sum
argument is used, but positivity of the 2-adic exponent is used immediately
and the small binary summands are bounded by their remainder, not by an
additional product estimate. -/

open Finset Nat ArithmeticFunction in
theorem OMA.solution : type_of% @OeisA193279.a_eq_self_of_perfect_of_even := by
  intro n hp he
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hp.2.ne'
  have hk : k ≠ 0 := by rintro rfl; exact Nat.not_even_iff_odd.2 hm (by simpa using he)
  let p := 2 ^ (k + 1) - 1
  have hP : p + 1 = 2 ^ (k + 1) := Nat.sub_add_cancel (Nat.one_le_two_pow (n := k + 1))
  have hp1 : 1 < p := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ k + 1 by omega)
    omega
  have hs : sigma 1 (2 ^ k) = p := by
    rw [sigma_one_apply_prime_pow prime_two, Nat.geomSum_eq le_rfl]; omega
  have h := (perfect_iff_sum_divisors_eq_two_mul hp.2).1 hp
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime
    ((Nat.coprime_two_left.2 hm).pow_left k), hs] at h
  have h' : p * sigma 1 m = (p + 1) * m := by rw [h, hP]; ring
  obtain ⟨j, rfl⟩ : p ∣ m :=
    (Nat.Coprime.dvd_of_dvd_mul_left (by simp : Nat.Coprime p (p + 1)) ⟨_, h'.symm⟩)
  have hj : ∑ d ∈ (p * j).properDivisors, d = j := by
    have := sum_divisors_eq_sum_properDivisors_add_self (n := p * j)
    rw [← sigma_one_apply] at this
    nlinarith
  have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have jj := sum_properDivisors_dvd (n := p*j) (by simp [hj])
  obtain rfl : j = 1 := by
    rw [hj] at jj
    exact jj.resolve_right (by nlinarith)

  rw [mul_one] at hp ⊢
  unfold OeisA193279.a
  let B (c x : ℕ) := x.bitIndices.toFinset.image (c * 2 ^ ·)
  have sumB (c x : ℕ) (hc : 0 < c) : ∑ i ∈ B c x, i = c * x := by
    dsimp only [B]
    rw [sum_image (fun _ _ _ _ h => Nat.pow_right_injective le_rfl
      (Nat.eq_of_mul_eq_mul_left hc h)), ← mul_sum, sum_toFinset_bitIndices_two_pow]
  have key : image (fun s : Finset ℕ => ∑ x ∈ s, x) (2 ^ k * p).properDivisors.powerset =
      range (2 ^ k * p + 1) := by
    ext x
    simp only [mem_image, mem_powerset, mem_range]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have := sum_le_sum_of_subset hs (f := fun i : ℕ => i)
      have := hp.1
      omega
    · intro hx
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hx) with rfl | hx
      · exact ⟨_, Subset.rfl, hp.1⟩
      have hq : x / p < 2 ^ k := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hr := Nat.mod_lt x (zero_lt_one.trans hp1)
      refine ⟨B 1 (x % p) ∪ B p (x / p), ?_, ?_⟩
      · intro a ha
        rw [mem_properDivisors]
        simp only [B, one_mul, mem_union, mem_image, List.mem_toFinset] at ha
        rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · have hi' := (two_pow_le_of_mem_bitIndices hi).trans_lt hr
          have hik : i < k + 1 := (Nat.pow_lt_pow_iff_right (by decide)).1 (by omega : 2 ^ i < 2 ^ (k + 1))
          exact ⟨(pow_dvd_pow 2 (by omega)).mul_right p, hi'.trans_le (Nat.le_mul_of_pos_left _ (by positivity))⟩
        · have hik : i < k := (Nat.pow_lt_pow_iff_right (by decide)).1 ((two_pow_le_of_mem_bitIndices hi).trans_lt hq)
          exact ⟨by rw [mul_comm p]; exact mul_dvd_mul_right (pow_dvd_pow 2 hik.le) p,
            by nlinarith [Nat.pow_lt_pow_right (a := 2) (by decide) hik]⟩
      · have d : Disjoint (B 1 (x % p)) (B p (x / p)) := by
          simp only [B, one_mul, disjoint_left, mem_image, List.mem_toFinset]
          rintro _ ⟨i, hi, rfl⟩ ⟨l, hl, h⟩
          have := two_pow_le_of_mem_bitIndices hi
          have := Nat.one_le_two_pow (n := l)
          nlinarith
        rw [sum_union d, sumB _ _ (by decide), sumB _ _ (by omega), one_mul, Nat.mod_add_div]
  rw [key]
  simp
