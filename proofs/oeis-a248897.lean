import OMAStatements.S_oeis_a248897

/-! Proof: telescoping `S (k+1) = 2 S k / (3 (k+1))` (partial fractions in the denominator
product), and `S 1 = 4 √3 π / 27` from the Mittag-Leffler expansion of the cotangent at
`1/3` and `1/6` (even/odd split of the alternating series). -/

namespace OMA.P248897
open Real OMA.S_oeis_a248897

noncomputable def g (n : ℤ) (j : ℕ) : ℝ := ((3 * n + 3 * j + 1 : ℤ) : ℝ)

noncomputable def f (k : ℕ) (n : ℤ) : ℝ :=
  (-1 : ℝ) ^ n.natAbs / ∏ j ∈ Finset.range (k + 1), g n j

lemma S_eq (k : ℕ) : S k = ∑' n : ℤ, f k n := rfl

lemma g_ne (n : ℤ) (j : ℕ) : g n j ≠ 0 := by
  unfold g
  exact Int.cast_ne_zero.mpr (by omega)

lemma sgn_succ (n : ℤ) : (-1 : ℝ) ^ (n + 1).natAbs = -(-1 : ℝ) ^ n.natAbs := by
  rcases Int.even_or_odd n with h | h
  · rw [Odd.neg_one_pow (Int.natAbs_odd.mpr h.add_one), Even.neg_one_pow (Int.natAbs_even.mpr h)]
  · rw [Even.neg_one_pow (Int.natAbs_even.mpr h.add_one), Odd.neg_one_pow (Int.natAbs_odd.mpr h)]
    ring

lemma f_succ (m : ℕ) (n : ℤ) :
    f (m + 1) n = (f m n + f m (n + 1)) / (3 * ((m : ℝ) + 1)) := by
  have h3 : f m (n + 1) = -(-1 : ℝ) ^ n.natAbs / ∏ j ∈ Finset.range (m + 1), g n (j + 1) := by
    unfold f
    rw [sgn_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    unfold g
    push_cast
    ring
  have hQ := Finset.prod_range_succ (g n) (m + 1)
  have hP := Finset.prod_range_succ' (g n) (m + 1)
  have hQ0 : ∏ j ∈ Finset.range (m + 1), g n j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => g_ne n j)
  have hP0 : ∏ j ∈ Finset.range (m + 1), g n (j + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => g_ne n _)
  have hG0 := g_ne n (m + 1)
  have hm : (3 : ℝ) * ((m : ℝ) + 1) ≠ 0 := by positivity
  have e : (∏ j ∈ Finset.range (m + 1), g n j) * g n (m + 1)
      = (∏ j ∈ Finset.range (m + 1), g n (j + 1)) * g n 0 := hQ.symm.trans hP
  have hg1 : g n (m + 1) = 3 * (n : ℝ) + 3 * ((m : ℝ) + 1) + 1 := by unfold g; push_cast; ring
  have hg0 : g n 0 = 3 * (n : ℝ) + 1 := by unfold g; push_cast; ring
  rw [h3]
  unfold f
  rw [hQ]
  set Q := ∏ j ∈ Finset.range (m + 1), g n j
  set P := ∏ j ∈ Finset.range (m + 1), g n (j + 1)
  set s := (-1 : ℝ) ^ n.natAbs
  rw [div_add_div _ _ hQ0 hP0, div_div, div_eq_div_iff (mul_ne_zero hQ0 hG0)
    (mul_ne_zero (mul_ne_zero hQ0 hP0) hm)]
  rw [hg1, hg0] at e
  rw [hg1]
  linear_combination (s * Q) * e

lemma summable_f1 : Summable (f 1) := by
  apply Summable.of_norm_bounded_eventually (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2))
  have : ∀ᶠ n : ℤ in Filter.cofinite, n ≠ 0 := by
    simpa using (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite
  filter_upwards [this] with n hn
  have hprod : ∏ j ∈ Finset.range (1 + 1), g n j = (((3 * n + 1) * (3 * n + 4) : ℤ) : ℝ) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, g]
    push_cast
    ring
  have hb : n ^ 2 ≤ |(3 * n + 1) * (3 * n + 4)| := by
    rcases lt_or_gt_of_ne hn with h | h
    · rcases eq_or_lt_of_le (show n ≤ -1 by omega) with h1 | h1
      · subst h1; norm_num
      · rw [abs_of_pos (by nlinarith)]
        nlinarith
    · rw [abs_of_pos (by nlinarith)]
      nlinarith
  have hb' : ((n : ℝ)) ^ 2 ≤ |(((3 * n + 1) * (3 * n + 4) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hb
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    positivity
  unfold f
  rw [hprod, norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_eq_abs]
  exact one_div_le_one_div_of_le hn2 hb'

lemma summable_f (m : ℕ) (hm : 1 ≤ m) : Summable (f m) := by
  induction m, hm using Nat.le_induction with
  | base => exact summable_f1
  | succ m _ ih =>
    have : f (m + 1) = fun n => (f m n + f m (n + 1)) / (3 * ((m : ℝ) + 1)) := by
      funext n; exact f_succ m n
    rw [this]
    exact (ih.add (ih.comp_injective (add_left_injective (1 : ℤ)))).div_const _

lemma S_succ (m : ℕ) (hm : 1 ≤ m) : S (m + 1) = 2 * S m / (3 * ((m : ℝ) + 1)) := by
  have hs := summable_f m hm
  rw [S_eq, S_eq]
  have : f (m + 1) = fun n => (f m n + f m (n + 1)) / (3 * ((m : ℝ) + 1)) := by
    funext n; exact f_succ m n
  rw [this, tsum_div_const]
  rw [show (∑' x : ℤ, (f m x + f m (x + 1))) = ∑' x : ℤ, f m x + ∑' x : ℤ, f m (x + 1) from
    hs.tsum_add (hs.comp_injective (add_left_injective (1 : ℤ)))]
  have h1 : ∑' n : ℤ, f m (n + 1) = ∑' n : ℤ, f m n :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (f m)
  rw [h1]
  ring

/-- Real form of the Mittag-Leffler expansion of the cotangent. -/
lemma cot_hasSum (x : ℝ) (hx : ∀ n : ℤ, (n : ℝ) ≠ x) :
    HasSum (fun n : ℕ => 1 / (x - (n + 1)) + 1 / (x + (n + 1)))
      (π * Real.cot (π * x) - 1 / x) := by
  have hz : (x : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    exact hx n (by exact_mod_cast hn)
  have h := (summable_cotTerm hz).hasSum
  rw [← cot_series_rep' hz] at h
  rw [← Complex.hasSum_ofReal]
  convert h using 1
  · funext n
    simp [cotTerm]
  · simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_cot]

lemma cot_third : Real.cot (π * (1 / 3)) = Real.sqrt 3 / 3 := by
  rw [Real.cot_eq_cos_div_sin, show π * (1 / 3) = π / 3 by ring, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  nlinarith [h3]

lemma cot_sixth : Real.cot (π * (1 / 6)) = Real.sqrt 3 := by
  rw [Real.cot_eq_cos_div_sin, show π * (1 / 6) = π / 6 by ring, Real.cos_pi_div_six,
    Real.sin_pi_div_six]
  ring

lemma noint (x : ℝ) (k : ℤ) (hx : 0 < x) (hx1 : x < 1) : (k : ℝ) ≠ x := by
  intro h
  rcases le_or_gt k 0 with hk | hk
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    linarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith

noncomputable def v (n : ℕ) : ℝ := (-1 : ℝ) ^ n * 2 / (1 - 9 * (n : ℝ) ^ 2)

lemma t3 (b : ℝ) (h : 1 - 9 * b ^ 2 ≠ 0) : 1 / (1 / 3 - b) + 1 / (1 / 3 + b) = 6 / (1 - 9 * b ^ 2) := by
  have h1 : (1 / 3 : ℝ) - b ≠ 0 := by
    intro h'; apply h; have : b = 1 / 3 := by linarith
    subst this; norm_num
  have h2 : (1 / 3 : ℝ) + b ≠ 0 := by
    intro h'; apply h; have : b = -1 / 3 := by linarith
    subst this; norm_num
  rw [div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h]
  ring

lemma t6 (b : ℝ) (h : 1 - 36 * b ^ 2 ≠ 0) :
    1 / (1 / 6 - b) + 1 / (1 / 6 + b) = 12 / (1 - 36 * b ^ 2) := by
  have h1 : (1 / 6 : ℝ) - b ≠ 0 := by
    intro h'; apply h; have : b = 1 / 6 := by linarith
    subst this; norm_num
  have h2 : (1 / 6 : ℝ) + b ≠ 0 := by
    intro h'; apply h; have : b = -1 / 6 := by linarith
    subst this; norm_num
  rw [div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h]
  ring

lemma hV : HasSum v (1 + 2 * π * Real.sqrt 3 / 9) := by
  have hC1 := cot_hasSum (1 / 3) (fun k => noint _ k (by norm_num) (by norm_num))
  have hC2 := cot_hasSum (1 / 6) (fun k => noint _ k (by norm_num) (by norm_num))
  rw [cot_third] at hC1
  rw [cot_sixth] at hC2
  set c1 : ℕ → ℝ := fun n : ℕ => 1 / (1 / 3 - ((n : ℝ) + 1)) + 1 / (1 / 3 + ((n : ℝ) + 1))
    with hc1
  set c2 : ℕ → ℝ := fun n : ℕ => 1 / (1 / 6 - ((n : ℝ) + 1)) + 1 / (1 / 6 + ((n : ℝ) + 1))
    with hc2
  have nn : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => k.cast_nonneg
  -- odd-indexed part of the `1/3` series is half the `1/6` series
  have eo : (fun k => c1 (2 * k + 1)) = fun k => c2 k / 2 := by
    funext k
    simp only [hc1, hc2]
    rw [t3, t6]
    all_goals push_cast
    all_goals first
      | (apply ne_of_lt; nlinarith [nn k])
      | ring
  have ho' : HasSum (fun k => c1 (2 * k + 1)) ((π * Real.sqrt 3 - 1 / (1 / 6)) / 2) := by
    rw [eo]; exact hC2.div_const 2
  have he' : Summable (fun k => c1 (2 * k)) :=
    hC1.summable.comp_injective (fun a b h => by simpa using h)
  have hsplit := he'.hasSum.even_add_odd ho'
  have hval := hsplit.unique hC1
  have he : HasSum (fun k => c1 (2 * k))
      (π * (Real.sqrt 3 / 3) - 1 / (1 / 3) - (π * Real.sqrt 3 - 1 / (1 / 6)) / 2) := by
    have : π * (Real.sqrt 3 / 3) - 1 / (1 / 3) - (π * Real.sqrt 3 - 1 / (1 / 6)) / 2
        = ∑' k, c1 (2 * k) := by linarith
    rw [this]; exact he'.hasSum
  have evo : (fun k => v (2 * k + 1)) = fun k => c1 (2 * k) * (-1 / 3) := by
    funext k
    simp only [v, hc1]
    rw [t3, Odd.neg_one_pow (odd_two_mul_add_one k)]
    all_goals push_cast
    all_goals first
      | (apply ne_of_lt; nlinarith [nn k])
      | ring
  have hvo : HasSum (fun k => v (2 * k + 1))
      ((π * (Real.sqrt 3 / 3) - 1 / (1 / 3) - (π * Real.sqrt 3 - 1 / (1 / 6)) / 2) * (-1 / 3)) := by
    rw [evo]; exact he.mul_right (-1 / 3)
  have eve : (fun k => v (2 * (k + 1))) = fun k => c2 k / 6 := by
    funext k
    simp only [v, hc2]
    rw [t6, Even.neg_one_pow (even_two_mul (k + 1))]
    all_goals push_cast
    all_goals first
      | (apply ne_of_lt; nlinarith [nn k])
      | ring
  have hve1 : HasSum (fun k => v (2 * (k + 1))) ((π * Real.sqrt 3 - 1 / (1 / 6)) / 6) := by
    rw [eve]; exact hC2.div_const 6
  have hv0 : v (2 * 0) = 2 := by norm_num [v]
  have hve : HasSum (fun k => v (2 * k)) ((π * Real.sqrt 3 - 1 / (1 / 6)) / 6 + 2) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, hv0, add_sub_cancel_right]
    exact hve1
  have hfin := hve.even_add_odd hvo
  have : (π * Real.sqrt 3 - 1 / (1 / 6)) / 6 + 2 +
      (π * (Real.sqrt 3 / 3) - 1 / (1 / 3) - (π * Real.sqrt 3 - 1 / (1 / 6)) / 2) * (-1 / 3)
      = 1 + 2 * π * Real.sqrt 3 / 9 := by ring
  rw [this] at hfin
  exact hfin

lemma S_one : S 1 = 4 * Real.sqrt 3 * π / 27 := by
  have hA := (summable_f1.hasSum).nat_add_neg_add_one
  have hterm : ∀ n : ℕ, f 1 n + f 1 (-(n + 1)) = (v n + v (n + 1)) / 3 := by
    intro n
    have e1 : ((n : ℤ)).natAbs = n := Int.natAbs_natCast n
    have e2 : (-((n : ℤ) + 1)).natAbs = n + 1 := by
      rw [Int.natAbs_neg]; exact_mod_cast Int.natAbs_natCast (n + 1)
    have hp : ∀ m : ℤ, ∏ j ∈ Finset.range (1 + 1), g m j = (3 * (m : ℝ) + 1) * (3 * m + 4) := by
      intro m
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, g]
      push_cast
      ring
    have h1 : f 1 (n : ℤ) = (-1 : ℝ) ^ n / ((3 * (n : ℝ) + 1) * (3 * n + 4)) := by
      unfold f; rw [hp, e1]; push_cast; ring
    have h2 : f 1 (-((n : ℤ) + 1)) = -(-1 : ℝ) ^ n / ((3 * (n : ℝ) + 2) * (3 * n - 1)) := by
      unfold f; rw [hp, e2, pow_succ]; push_cast; ring
    rw [h1, h2]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    have a1 : (3 * (n : ℝ) + 1) ≠ 0 := by positivity
    have a2 : (3 * (n : ℝ) + 4) ≠ 0 := by positivity
    have a3 : (3 * (n : ℝ) + 2) ≠ 0 := by positivity
    have a4 : (3 * (n : ℝ) - 1) ≠ 0 := by
      intro h
      have : (3 : ℝ) * n = 1 := by linarith
      have h' : (3 : ℕ) * n = 1 := by exact_mod_cast this
      omega
    have a5 : (1 : ℝ) - 9 * (n : ℝ) ^ 2 ≠ 0 := by
      intro h
      have : (9 : ℝ) * n ^ 2 = 1 := by linarith
      have h' : (9 : ℕ) * n ^ 2 = 1 := by exact_mod_cast this
      omega
    simp only [v]
    push_cast
    have d5 : (1 : ℝ) - 9 * (n : ℝ) ^ 2 = -((3 * (n : ℝ) - 1) * (3 * n + 1)) := by ring
    have d6 : (1 : ℝ) - 9 * ((n : ℝ) + 1) ^ 2 = -((3 * (n : ℝ) + 2) * (3 * n + 4)) := by ring
    rw [d5, d6, pow_succ]
    field_simp
    ring
  have hB : HasSum (fun n : ℕ => (v n + v (n + 1)) / 3)
      ((1 + 2 * π * Real.sqrt 3 / 9 + (1 + 2 * π * Real.sqrt 3 / 9 - 2)) / 3) := by
    have h1 : HasSum (fun n : ℕ => v (n + 1)) (1 + 2 * π * Real.sqrt 3 / 9 - 2) := by
      have := (hasSum_nat_add_iff' 1).mpr hV
      simpa [v] using this
    exact (hV.add h1).div_const 3
  have hA' : HasSum (fun n : ℕ => (v n + v (n + 1)) / 3) (S 1) := by
    rw [S_eq]
    convert hA using 1
    funext n
    exact (hterm n).symm
  rw [hA'.unique hB]
  ring

end OMA.P248897

open OMA.P248897 OMA.S_oeis_a248897 in
theorem OMA.solution : type_of% @OMA.S_oeis_a248897.main := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [S_one]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one]
    ring
  | succ m hm ih =>
    rw [ih, S_succ m hm, Nat.factorial_succ]
    push_cast
    field_simp
    ring
