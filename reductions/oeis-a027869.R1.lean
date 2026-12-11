import OMAStatements.S_oeis_a027869

/-!
# Decimal zero counts in factorials from two-digit blocks

The decimal digit list is little-endian. Split it into the units and tens
columns of successive two-digit blocks, leaving a final unpaired digit in
its units column. The open estimates ask each column to contribute 1/20
of the full digit count as zeros. The trailing-zero correction in the
original normalization is negligible: the 5-adic valuation is at most
`n / 4`, while the factorial's decimal length grows superlinearly.
-/

namespace OMA.R_oeis_a027869_R1

open OMA.S_oeis_a027869
open Filter Topology

private theorem count_zero_columns (digits : List ℕ) :
    digits.count 0 =
      (digits.zipIdx.filter (fun entry => entry.2 % 2 == 0)).countP
        (fun entry => entry.1 == 0) +
      (digits.zipIdx.filter (fun entry => !(entry.2 % 2 == 0))).countP
        (fun entry => entry.1 == 0) := by
  calc
    digits.count 0 = (digits.zipIdx.map Prod.fst).count 0 := by rw [List.zipIdx_map_fst]
    _ = digits.zipIdx.countP (fun entry => entry.1 == 0) := by
      simp only [List.count_eq_countP, List.countP_map, Function.comp_def]
    _ = _ := List.countP_eq_countP_filter_add _ _ _

private theorem mul_lt_totalDigits (K n : ℕ) (hn : 2 * 10 ^ (2 * K) ≤ n) :
    K * n < totalDigits n := by
  let m := n / 2
  have hm : m ≤ n := Nat.div_le_self _ _
  have hml : 10 ^ (2 * K) ≤ m := by dsimp [m]; omega
  have hspan : n ≤ 2 * (n - m) := by dsimp [m]; omega
  have hpower : (10 : ℕ) ^ (K * n) ≤ n.factorial := calc
    (10 : ℕ) ^ (K * n) ≤ 10 ^ ((2 * K) * (n - m)) := by
      apply Nat.pow_le_pow_right (by decide)
      simpa only [mul_left_comm, ← mul_assoc, Nat.mul_comm 2 K] using
        Nat.mul_le_mul_left K hspan
    _ = (10 ^ (2 * K)) ^ (n - m) := by rw [pow_mul]
    _ ≤ m ^ (n - m) := Nat.pow_le_pow_left hml _
    _ ≤ m.factorial * m ^ (n - m) := by
      simpa using Nat.mul_le_mul_right (m ^ (n - m)) (Nat.factorial_pos m)
    _ ≤ n.factorial := Nat.factorial_mul_pow_sub_le_factorial hm
  exact (Nat.lt_digits_length_iff (by decide) n.factorial).2 hpower

private theorem totalDigits_pos (n : ℕ) : 0 < (totalDigits n : ℝ) := by
  have h : 0 < totalDigits n := by
    unfold totalDigits
    rw [Nat.length_digits _ _ (by decide) (Nat.factorial_ne_zero _)]
    omega
  exact_mod_cast h

private theorem trailingShare_tendsto_zero :
    Tendsto (fun n : ℕ => (trailingZeros n : ℝ) / (totalDigits n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (by positivity)
  · intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    have hεK : 1 < ε * (K : ℝ) := by
      simpa only [mul_comm] using (div_lt_iff₀ hε).1 hK
    filter_upwards [eventually_ge_atTop (2 * 10 ^ (2 * K) : ℕ)] with n hn
    have hlen : (K : ℝ) * (n : ℝ) < (totalDigits n : ℝ) := by
      exact_mod_cast mul_lt_totalDigits K n hn
    have htrail : (trailingZeros n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.factorization_factorial_le_div_pred (by decide : Nat.Prime 5) n).trans
        (Nat.div_le_self _ _)
    apply (div_lt_iff₀ (totalDigits_pos n)).2
    calc
      (trailingZeros n : ℝ) ≤ n := htrail
      _ = 1 * (n : ℝ) := (one_mul _).symm
      _ ≤ (ε * (K : ℝ)) * n := mul_le_mul_of_nonneg_right hεK.le (by positivity)
      _ = ε * ((K : ℝ) * n) := mul_assoc _ _ _
      _ < ε * (totalDigits n : ℝ) := mul_lt_mul_of_pos_left hlen hε

/-- Zeros in the units column of the two-digit blocks. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    (((Nat.digits 10 n.factorial).zipIdx.filter
      (fun entry => entry.2 % 2 == 0)).countP (fun entry => entry.1 == 0) : ℝ) /
      (totalDigits n : ℝ)) atTop (𝓝 (1 / 20 : ℝ))

/-- Zeros in the tens column of the two-digit blocks. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    (((Nat.digits 10 n.factorial).zipIdx.filter
      (fun entry => !(entry.2 % 2 == 0))).countP (fun entry => entry.1 == 0) : ℝ) /
      (totalDigits n : ℝ)) atTop (𝓝 (1 / 20 : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a027869.main := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  have hzero : Tendsto (fun n : ℕ => (zeroCount n : ℝ) / (totalDigits n : ℝ))
      atTop (𝓝 (1 / 10 : ℝ)) := by
    convert h₁.add h₂ using 1
    · funext n
      have hcols : (zeroCount n : ℝ) =
          ((Nat.digits 10 n.factorial).zipIdx.filter
            (fun entry => entry.2 % 2 == 0)).countP (fun entry => entry.1 == 0) +
          ((Nat.digits 10 n.factorial).zipIdx.filter
            (fun entry => !(entry.2 % 2 == 0))).countP (fun entry => entry.1 == 0) := by
        exact_mod_cast count_zero_columns (Nat.digits 10 n.factorial)
      simp only [hcols, add_div]
    · norm_num
  have hden : Tendsto (fun n : ℕ => 1 + 9 * ((trailingZeros n : ℝ) / (totalDigits n : ℝ)))
      atTop (𝓝 (1 : ℝ)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (trailingShare_tendsto_zero.const_mul (9 : ℝ))
  have hlimit := (hzero.const_mul (10 : ℝ)).div hden (by norm_num)
  convert hlimit using 1
  · funext n
    change (zeroCount n : ℝ) / ((9 * (trailingZeros n : ℝ) + (totalDigits n : ℝ)) / 10) =
      (10 * ((zeroCount n : ℝ) / (totalDigits n : ℝ))) /
        (1 + 9 * ((trailingZeros n : ℝ) / (totalDigits n : ℝ)))
    have hD := totalDigits_pos n
    have hpos : 0 < 9 * (trailingZeros n : ℝ) + (totalDigits n : ℝ) := by positivity
    have hpos' : 0 < 1 + 9 * ((trailingZeros n : ℝ) / (totalDigits n : ℝ)) := by positivity
    field_simp [hD.ne', hpos.ne', hpos'.ne'] <;> ring
  · norm_num

end OMA.R_oeis_a027869_R1
