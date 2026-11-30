import OMAStatements.S_mo_92710

open Finset

private lemma valuation_nat_eq_one {p m : ℕ} [Fact p.Prime] (hm : 0 < m) (hlt : m < p) :
    Rat.padicValuation p (m : ℚ) = 1 := by
  rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_eq_one_iff,
    Int.natCast_dvd_natCast]
  exact Nat.not_dvd_of_pos_of_lt hm hlt

private lemma valuation_nat_le_one (p m : ℕ) [Fact p.Prime] :
    Rat.padicValuation p (m : ℚ) ≤ 1 := by
  simpa only [← Rat.padicValuation_cast, Int.cast_natCast] using
    Int.padicValuation_le_one p (m : ℤ)

private lemma valuation_mul_le_one {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : Rat.padicValuation p a ≤ 1) (hb : Rat.padicValuation p b ≤ 1) :
    Rat.padicValuation p (a * b) ≤ 1 := by
  rw [map_mul]
  exact mul_le_one' ha hb

-- The Bernoulli recurrence divides only by integers strictly below p in this range.
private lemma bernoulli_integral {p : ℕ} [Fact p.Prime] (i : ℕ) (hi : i + 1 < p) :
    Rat.padicValuation p (bernoulli i) ≤ 1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    let s := ∑ j ∈ range i, ((i + 1).choose j : ℚ) * bernoulli j
    have hs : Rat.padicValuation p s ≤ 1 :=
      (Rat.padicValuation p).map_sum_le fun j hj => by
        have hjlt := mem_range.mp hj
        exact valuation_mul_le_one (valuation_nat_le_one _ _) (ih j hjlt (by omega))
    have hrec := sum_bernoulli (i + 1)
    rw [sum_range_succ, if_neg (by omega), Nat.choose_succ_self_right] at hrec
    change s + ((i + 1 : ℕ) : ℚ) * bernoulli i = 0 at hrec
    have heq : bernoulli i = -s / ((i + 1 : ℕ) : ℚ) := by
      apply (eq_div_iff (by positivity)).2
      linarith
    rw [heq, map_div₀, Valuation.map_neg, valuation_nat_eq_one (by omega) hi, div_one]
    exact hs

private lemma int_div_pow_integral_iff {p : ℕ} [Fact p.Prime] (z : ℤ) (k : ℕ) :
    Rat.padicValuation p ((z : ℚ) / (p : ℚ) ^ k) ≤ 1 ↔ (p : ℤ) ^ k ∣ z := by
  have hp : p.Prime := Fact.out
  have hpow : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  constructor
  · intro hz
    let r := (z : ℚ) / (p : ℚ) ^ k
    have hden : ¬ p ∣ r.den := Rat.padicValuation_le_one_iff.mp hz
    have hcop : IsCoprime ((p : ℤ) ^ k) (r.den : ℤ) := by
      rw [← Nat.cast_pow, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
      exact (hp.coprime_iff_not_dvd.mpr hden).pow_left _
    have hfrac : (r.num : ℚ) / r.den = (z : ℚ) / (p : ℚ) ^ k := r.num_div_den
    have hcross := (div_eq_div_iff (by positivity) hpow).mp hfrac
    have heq : r.num * (p : ℤ) ^ k = z * (r.den : ℤ) := by exact_mod_cast hcross
    exact hcop.dvd_of_dvd_mul_right ⟨r.num, by rw [← heq, mul_comm]⟩
  · rintro ⟨a, rfl⟩
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_comm,
      mul_div_cancel_right₀ _ hpow]
    exact Int.padicValuation_le_one p a

private lemma rational_div_prime_integral_iff {p : ℕ} [Fact p.Prime] (b : ℚ)
    (hb : Rat.padicValuation p b ≤ 1) :
    Rat.padicValuation p (b / (p : ℚ)) ≤ 1 ↔ (p : ℤ) ∣ b.num := by
  have hden : Rat.padicValuation p (b.den : ℚ) = 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_eq_one_iff,
      Int.natCast_dvd_natCast]
    exact Rat.padicValuation_le_one_iff.mp hb
  have hv : Rat.padicValuation p b = Rat.padicValuation p (b.num : ℚ) := by
    conv_lhs => rw [← b.num_div_den]
    rw [map_div₀, hden, div_one]
  have hiff := int_div_pow_integral_iff (p := p) b.num 1
  rw [pow_one, pow_one, map_div₀, ← hv, ← map_div₀] at hiff
  exact hiff

private lemma power_sum_dvd_iff {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (hnp : n ≤ p - 3) :
    p ^ 2 ∣ ∑ j ∈ Icc 1 p, j ^ n ↔ (p : ℤ) ∣ (bernoulli n).num := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hnp' : n + 1 < p := by omega
  let f (i : ℕ) := bernoulli i * ((n + 1).choose i : ℚ) *
      (p : ℚ) ^ (n + 1 - i) / ((n + 1 : ℕ) : ℚ)
  let g (i : ℕ) := bernoulli i * ((n + 1).choose i : ℚ) *
      (p : ℚ) ^ (n - 1 - i) / ((n + 1 : ℕ) : ℚ)
  let s := ∑ j ∈ Icc 1 p, j ^ n
  have hic : (∑ j ∈ Ico 1 p, (j : ℚ) ^ n) = ∑ j ∈ range p, (j : ℚ) ^ n := by
    rw [sum_range_eq_add_Ico _ hp.one_le]
    simp [show n ≠ 0 by omega]
  have hfaulhaber : (s : ℚ) = (∑ i ∈ range n, f i) + p * bernoulli n + (p : ℚ) ^ n := by
    dsimp only [s]
    push_cast
    have hinterval : Icc 1 p = insert p (Ico 1 p) := by
      ext j
      simp only [mem_Icc, mem_insert, mem_Ico]
      omega
    rw [hinterval, sum_insert (by simp), hic, sum_range_pow p n, sum_range_succ]
    rw [← show ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 by simp]
    change (p : ℚ) ^ n + ((∑ i ∈ range n, f i) + f n) = _
    have hlast : f n = p * bernoulli n := by
      dsimp only [f]
      rw [Nat.choose_succ_self_right, show n + 1 - n = 1 by omega, pow_one]
      field_simp
    rw [hlast]
    ring
  -- After division by p squared, only the top Bernoulli term may have p in its reduced denominator.
  have hscaled : (s : ℚ) / (p : ℚ) ^ 2 = bernoulli n / p +
      ((∑ i ∈ range n, g i) + (p : ℚ) ^ (n - 2)) := by
    have hrem : (∑ i ∈ range n, f i) / (p : ℚ) ^ 2 = ∑ i ∈ range n, g i := by
      rw [sum_div]
      exact sum_congr rfl fun i hi => by
        have := mem_range.mp hi
        dsimp only [f, g]
        rw [show n + 1 - i = (n - 1 - i) + 2 by omega, pow_add]
        field_simp [hp0]
    rw [hfaulhaber, add_div, add_div, hrem]
    have hmain : (p : ℚ) * bernoulli n / (p : ℚ) ^ 2 = bernoulli n / p := by
      field_simp [hp0]
    have htop : (p : ℚ) ^ n / (p : ℚ) ^ 2 = (p : ℚ) ^ (n - 2) := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ hp0)
    rw [hmain, htop]
    ring
  have hsmall : Rat.padicValuation p ((∑ i ∈ range n, g i) + (p : ℚ) ^ (n - 2)) ≤ 1 := by
    apply (Rat.padicValuation p).map_add_le
    · apply (Rat.padicValuation p).map_sum_le
      intro i hi
      have := mem_range.mp hi
      dsimp only [g]
      rw [map_div₀, valuation_nat_eq_one (by omega) hnp', div_one]
      apply valuation_mul_le_one
      · exact valuation_mul_le_one (bernoulli_integral i (by omega)) (valuation_nat_le_one _ _)
      · simpa only [Nat.cast_pow] using valuation_nat_le_one p (p ^ (n - 1 - i))
    · simpa only [Nat.cast_pow] using valuation_nat_le_one p (p ^ (n - 2))
  have hsum_val : Rat.padicValuation p ((s : ℚ) / (p : ℚ) ^ 2) ≤ 1 ↔
      Rat.padicValuation p (bernoulli n / (p : ℚ)) ≤ 1 := by
    rw [hscaled]
    constructor
    · intro h
      simpa only [add_sub_cancel_right] using (Rat.padicValuation p).map_sub_le h hsmall
    · exact fun h => (Rat.padicValuation p).map_add_le h hsmall
  have hdvd : p ^ 2 ∣ s ↔ Rat.padicValuation p ((s : ℚ) / (p : ℚ) ^ 2) ≤ 1 := by
    have hcast : p ^ 2 ∣ s ↔ (p : ℤ) ^ 2 ∣ (s : ℤ) := by
      rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
    exact hcast.trans (by simpa only [Int.cast_natCast] using
      (int_div_pow_integral_iff (p := p) (s : ℤ) 2).symm)
  exact hdvd.trans (hsum_val.trans
    (rational_div_prime_integral_iff (bernoulli n) (bernoulli_integral n hnp')))

theorem OMA.solution : type_of% @OMA.S_mo_92710.main := by
  intro p hp _
  unfold OMA.S_mo_92710.Irregular
  constructor
  · rintro ⟨n, he, hn, hnp, h⟩
    exact ⟨n, he, hn, hnp, (power_sum_dvd_iff hp hn hnp).mpr h⟩
  · rintro ⟨n, he, hn, hnp, h⟩
    exact ⟨n, he, hn, hnp, (power_sum_dvd_iff hp hn hnp).mp h⟩
