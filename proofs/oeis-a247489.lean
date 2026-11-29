import OMAStatements.S_oeis_a247489

-- Problem: A247489 (hypergeometric representation of sums of binomial(n-(k-1)j, j)).
-- Credit: @SSmurf
-- Method: the product over j < c of the rising factorials ((j - n)/c)_m telescopes into
-- prod_{t < c m} (t - n)/c = (-1)^(c m) n^(falling c m) / c^(c m); the ratio of the two products
-- times z^m / m! is then binomial(n - (k-1) m, m), term by term.

namespace SSmurfA247489

open OMA.S_oeis_a247489

lemma prod_poch (c n m : ℕ) :
    ∏ j ∈ Finset.range c, poch (((j : ℚ) - n) / c) m =
      ∏ t ∈ Finset.range (c * m), (((t : ℚ) - n) / c) := by
  induction m with
  | zero => simp [poch]
  | succ m ih =>
    simp only [poch, Finset.prod_range_succ] at ih ⊢
    rw [Finset.prod_mul_distrib, ih, Nat.mul_succ, Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hjc := Finset.mem_range.mp hj
    have hc : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
    push_cast
    field_simp
    ring

lemma prod_sub (n N : ℕ) (h : N ≤ n) :
    ∏ t ∈ Finset.range N, ((t : ℚ) - n) = (-1) ^ N * (n.descFactorial N : ℚ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (by omega : N ≤ n)]
    ring

lemma prod_div (c n N : ℕ) (h : N ≤ n) :
    ∏ t ∈ Finset.range N, (((t : ℚ) - n) / c) = (-1) ^ N * (n.descFactorial N : ℚ) / (c : ℚ) ^ N := by
  rw [Finset.prod_div_distrib, prod_sub n N h, Finset.prod_const, Finset.card_range]

lemma term (c n m : ℕ) (h : (c + 1) * m ≤ n) :
    (∏ j ∈ Finset.range (c + 1), poch (((j : ℚ) - n) / ((c + 1 : ℕ) : ℚ)) m) /
        (∏ j ∈ Finset.range c, poch (((j : ℚ) - n) / ((c : ℕ) : ℚ)) m) *
        (-(((c + 1 : ℕ) : ℚ) ^ (c + 1)) / ((c : ℕ) : ℚ) ^ c) ^ m / (m.factorial : ℚ) =
      ((n - c * m).choose m : ℚ) := by
  rw [prod_poch, prod_poch, prod_div _ _ _ h, prod_div _ _ _ (by nlinarith)]
  have hsplit : n.descFactorial ((c + 1) * m) =
      (n - c * m).descFactorial m * n.descFactorial (c * m) := by
    rw [← Nat.descFactorial_mul_descFactorial (show c * m ≤ (c + 1) * m by nlinarith)]
    congr 2
    rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  have hA : (n.descFactorial (c * m) : ℚ) ≠ 0 := by
    have : n.descFactorial (c * m) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; nlinarith
    exact_mod_cast this
  have hcp : ((c : ℕ) : ℚ) ^ (c * m) ≠ 0 := by
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc; simp
    · have : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
      exact pow_ne_zero _ this
  have hc1 : ((c + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hF : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  rw [hsplit, Nat.descFactorial_eq_factorial_mul_choose (n - c * m) m]
  have hz : (-(((c + 1 : ℕ) : ℚ) ^ (c + 1)) / ((c : ℕ) : ℚ) ^ c) ^ m =
      (-1) ^ m * ((c + 1 : ℕ) : ℚ) ^ ((c + 1) * m) / ((c : ℕ) : ℚ) ^ (c * m) := by
    rw [div_pow, neg_pow, pow_mul, pow_mul]
  rw [hz]
  have hs : ((-1 : ℚ) ^ ((c + 1) * m)) = (-1) ^ (c * m) * (-1) ^ m := by
    rw [← pow_add, add_mul, one_mul]
  have hss : ((-1 : ℚ) ^ m) * (-1) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  have hu : ((-1 : ℚ) ^ (c * m)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpc : ((c + 1 : ℕ) : ℚ) ^ ((c + 1) * m) ≠ 0 := pow_ne_zero _ hc1
  rw [hs]
  push_cast
  field_simp
  have h2 : ((-1 : ℚ) ^ m) ^ 2 = 1 := by rw [sq, hss]
  rw [h2, one_mul]

end SSmurfA247489

theorem OMA.solution : type_of% @OMA.S_oeis_a247489.main := by
  intro k n hk _
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  unfold OMA.S_oeis_a247489.hyp OMA.S_oeis_a247489.z
  simp only [Nat.add_sub_cancel]
  push_cast
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : (c + 1) * m ≤ n := by
    have := Finset.mem_range.mp hm
    have h2 : m ≤ n / (c + 1) := by omega
    have := (Nat.le_div_iff_mul_le (by omega)).mp h2
    linarith
  have := SSmurfA247489.term c n m hm'
  push_cast at this
  exact this
