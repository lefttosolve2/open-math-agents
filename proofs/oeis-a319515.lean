import OMAStatements.S_oeis_a319515

/-!
# A319515: `a(n)/n → e`

AI-assisted (Claude). Credit @timlantin.

For `n ≥ 2` the remainder of `∑_{k ≤ n} k^k` modulo `n^n` is `U = ∑_{k < n} k^k`, and
`(n-1)^(n-1) ≤ U ≤ (n-1)^(n-1) + 2 (n-1)^(n-2)`. Writing `x = n - 1`, the floor quotient
`a(n) = ⌊n^n / U⌋` satisfies
`(1 + 1/x)^x / (1 + 2/x) - 1/(x+1) ≤ a(n)/n ≤ (1 + 1/x)^x`,
and both bounds tend to `e`.
-/

open Filter Topology

namespace OMA.P319515

open OMA.S_oeis_a319515

lemma two_pow_lt (m : ℕ) (hm : 1 ≤ m) : 2 * m ^ m < (m + 1) ^ (m + 1) := by
  have h1 : m ^ m < (m + 1) ^ m := Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega)
  have h2 : (m + 1) ^ (m + 1) = (m + 1) ^ m * (m + 1) := pow_succ _ _
  have h3 : (m ^ m + 1) * 2 ≤ (m + 1) ^ m * (m + 1) := Nat.mul_le_mul h1 (by omega)
  linarith

lemma sum_le (m : ℕ) : (∑ k ∈ Finset.Icc 1 m, k ^ k) ≤ 2 * m ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · have := two_pow_lt m h
      linarith

lemma bounds (j : ℕ) :
    (1 + 1 / ((j + 1 : ℕ) : ℝ)) ^ (j + 1) / (1 + 2 / ((j + 1 : ℕ) : ℝ))
        - 1 / (((j + 1 : ℕ) : ℝ) + 1) ≤ (a (j + 2) : ℝ) / ((j + 2 : ℕ) : ℝ) ∧
      (a (j + 2) : ℝ) / ((j + 2 : ℕ) : ℝ) ≤ (1 + 1 / ((j + 1 : ℕ) : ℝ)) ^ (j + 1) := by
  have hU1 : (j + 1) ^ (j + 1) ≤ ∑ k ∈ Finset.Icc 1 (j + 1), k ^ k :=
    Finset.single_le_sum (f := fun k => k ^ k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
  have hU2 : ∑ k ∈ Finset.Icc 1 (j + 1), k ^ k ≤ (j + 1) ^ (j + 1) + 2 * (j + 1) ^ j := by
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 := sum_le j
    have h2 : j ^ j ≤ (j + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ j) j
    linarith
  have hU3 : ∑ k ∈ Finset.Icc 1 (j + 1), k ^ k < (j + 1 + 1) ^ (j + 1 + 1) :=
    lt_of_le_of_lt (sum_le (j + 1)) (two_pow_lt (j + 1) (by omega))
  have ha : a (j + 2) = (j + 1 + 1) ^ (j + 1 + 1) / ∑ k ∈ Finset.Icc 1 (j + 1), k ^ k := by
    show a (j + 1 + 1) = _
    unfold a
    rw [if_neg (by omega), Finset.sum_Icc_succ_top (by omega), Nat.add_mod_right,
      Nat.mod_eq_of_lt hU3]
  rw [ha]
  generalize (∑ k ∈ Finset.Icc 1 (j + 1), k ^ k) = U at *
  have hUpos : 0 < U := lt_of_lt_of_le (by positivity) hU1
  have hq1 : (j + 1 + 1) ^ (j + 1 + 1) / U * U ≤ (j + 1 + 1) ^ (j + 1 + 1) :=
    Nat.div_mul_le_self _ _
  have hq2 : (j + 1 + 1) ^ (j + 1 + 1) < U * ((j + 1 + 1) ^ (j + 1 + 1) / U + 1) :=
    Nat.lt_mul_div_succ _ hUpos
  generalize (j + 1 + 1) ^ (j + 1 + 1) / U = q at *
  have e2 : ((j + 2 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e2]
  have c1 : ((j + 1 : ℕ) : ℝ) ^ (j + 1) ≤ (U : ℝ) := by exact_mod_cast hU1
  have c2 : (U : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ (j + 1) + 2 * ((j + 1 : ℕ) : ℝ) ^ j := by
    exact_mod_cast hU2
  have c3 : (q : ℝ) * U ≤ (((j + 1 : ℕ) : ℝ) + 1) ^ (j + 1 + 1) := by exact_mod_cast hq1
  have c4 : (((j + 1 : ℕ) : ℝ) + 1) ^ (j + 1 + 1) < U * ((q : ℝ) + 1) := by
    exact_mod_cast hq2
  have hx : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  generalize ((j + 1 : ℕ) : ℝ) = x at *
  have hP : 0 < x ^ (j + 1) := by positivity
  have hQ : (x + 1) ^ (j + 1 + 1) = (x + 1) ^ (j + 1) * (x + 1) := pow_succ _ _
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hxe : (1 : ℝ) + 1 / x = (x + 1) / x := by field_simp
  constructor
  · have E : (1 + 1 / x) ^ (j + 1) / (1 + 2 / x)
        = (x + 1) ^ (j + 1) / (x ^ (j + 1) + 2 * x ^ j) := by
      rw [hxe, div_pow]
      field_simp
      ring
    rw [E, sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right c2 (by linarith : (0 : ℝ) ≤ q + 1)
    nlinarith
  · rw [hxe, div_pow, div_le_div_iff₀ (by positivity) hP]
    have h := mul_le_mul_of_nonneg_left c1 hq0
    nlinarith

lemma limit :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 (Real.exp 1)) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  have hF : Tendsto (fun m : ℕ => (1 + 1 / (m : ℝ)) ^ m) atTop (𝓝 (Real.exp 1)) :=
    Real.tendsto_one_add_div_pow_exp 1
  have hG : Tendsto (fun m : ℕ => (1 + 1 / (m : ℝ)) ^ m / (1 + 2 / (m : ℝ))
      - 1 / ((m : ℝ) + 1)) atTop (𝓝 (Real.exp 1)) := by
    have h2 : Tendsto (fun m : ℕ => 1 + 2 / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 2)
    have h3 := (hF.div h2 (by norm_num)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    convert h3 using 2 <;> simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hG.comp (tendsto_add_atTop_nat 1))
    (hF.comp (tendsto_add_atTop_nat 1)) (fun j => (bounds j).1) (fun j => (bounds j).2)

end OMA.P319515

theorem OMA.solution : type_of% @OMA.S_oeis_a319515.main := OMA.P319515.limit
