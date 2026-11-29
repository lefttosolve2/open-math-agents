import OMAStatements.S_mo_354276

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_mo_354276

namespace MO354276Proof

/-- Binary digit sum (popcount) of a natural number. -/
private def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)

private lemma popcount_two_mul (n : ℕ) : popcount (2 * n) = popcount n := by
  cases n with
  | zero => rfl
  | succ m =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, popcount]
    have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hmod, hdiv, zero_add]

private lemma popcount_two_mul_add_one (n : ℕ) : popcount (2 * n + 1) = 1 + popcount n := by
  rw [popcount]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv]

private lemma popcount_pow_two_sub_one (k : ℕ) : popcount (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [popcount]
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have heq : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [pow_succ']
      omega
    rw [heq, popcount_two_mul_add_one, ih]
    omega

private lemma popcount_mul_pow_two_sub_one (k m : ℕ) (hm : Odd m) :
    popcount (2 ^ k * m) + k = popcount (2 ^ k * m - 1) + 1 := by
  induction k with
  | zero =>
    rcases hm with ⟨r, rfl⟩
    simp [popcount_two_mul_add_one, popcount_two_mul]
    omega
  | succ k ih =>
    have hmpos : 1 ≤ m := by rcases hm with ⟨r, rfl⟩; omega
    have hpos : 1 ≤ 2 ^ k * m := Nat.mul_pos (Nat.one_le_pow k 2 (by omega)) hmpos
    have h1 : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
    have h2 : 2 ^ (k + 1) * m - 1 = 2 * (2 ^ k * m - 1) + 1 := by
      rw [h1]
      omega
    rw [h2, h1, popcount_two_mul, popcount_two_mul_add_one]
    omega

private lemma exists_odd_mul_pow_two (n : ℕ) (hn : 1 ≤ n) :
    ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n % 2 = 1
    · exact ⟨0, n, ⟨n / 2, by omega⟩, by simp⟩
    · obtain ⟨k, m, hm, hdiv⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨k + 1, m, hm, ?_⟩
      rw [pow_succ', mul_assoc, ← hdiv]
      omega

private lemma factorial_mul_pow_popcount (n : ℕ) :
    ∃ u : ℕ, Odd u ∧ n.factorial * 2 ^ popcount n = u * 2 ^ n := by
  induction n with
  | zero => exact ⟨1, ⟨0, rfl⟩, by simp [popcount]⟩
  | succ n ih =>
    obtain ⟨u, hu, heq⟩ := ih
    obtain ⟨k, m, hm, hn1⟩ := exists_odd_mul_pow_two (n + 1) (by omega)
    have hpop := popcount_mul_pow_two_sub_one k m hm
    rw [← hn1, Nat.add_sub_cancel] at hpop
    refine ⟨m * u, hm.mul hu, ?_⟩
    calc
      (n + 1).factorial * 2 ^ popcount (n + 1)
        = (n + 1) * n.factorial * 2 ^ popcount (n + 1) := by rw [Nat.factorial_succ]
      _ = (2 ^ k * m) * n.factorial * 2 ^ popcount (n + 1) := by rw [hn1]
      _ = m * (n.factorial * (2 ^ popcount (n + 1) * 2 ^ k)) := by ring
      _ = m * (n.factorial * 2 ^ (popcount (n + 1) + k)) := by rw [← pow_add]
      _ = m * (n.factorial * 2 ^ (popcount n + 1)) := by rw [hpop]
      _ = m * (n.factorial * 2 ^ popcount n) * 2 := by rw [pow_succ]; ring
      _ = m * (u * 2 ^ n) * 2 := by rw [heq]
      _ = (m * u) * 2 ^ (n + 1) := by rw [pow_succ]; ring

private lemma pow_popcount_le (n : ℕ) : 2 ^ popcount n ≤ n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [popcount]
    | m + 1 =>
      by_cases h : (m + 1) % 2 = 0
      · have heq : m + 1 = 2 * ((m + 1) / 2) := by omega
        rw [heq, popcount_two_mul]
        have := ih ((m + 1) / 2) (by omega)
        omega
      · have heq : m + 1 = 2 * ((m + 1) / 2) + 1 := by omega
        rw [heq, popcount_two_mul_add_one, pow_add, pow_one]
        have := ih ((m + 1) / 2) (by omega)
        omega

/-- Witness sequence `a(n) = n! / 2^n`. -/
private def seq (n : ℕ) : ℚ := (n.factorial : ℚ) / (2 : ℚ) ^ n

private lemma seq_isHolonomic : IsHolonomic seq := by
  refine ⟨1, fun _ => Polynomial.X + 1, fun _ => Polynomial.C 2, Nat.zero_lt_one, ?_, ?_⟩
  · intro _ _ _
    simp
  · intro n _
    simp only [Fin.sum_univ_one, Fin.val_zero, add_zero, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
    unfold seq
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    ring

private lemma seq_den (n : ℕ) : (seq n).den = 2 ^ popcount n := by
  obtain ⟨u, hu, heq⟩ := factorial_mul_pow_popcount n
  have hcop2 : Nat.Coprime u 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hdvd
      rcases hdvd with ⟨t, ht⟩
      rcases hu with ⟨r, hr⟩
      omega)).symm
  have hcop : Nat.Coprime u (2 ^ popcount n) := hcop2.pow_right (popcount n)
  let r : ℚ :=
    { num := (u : ℤ)
      den := 2 ^ popcount n
      den_nz := by positivity
      reduced := by simpa using hcop }
  have hr : (r : ℚ) = (u : ℚ) / ((2 ^ popcount n : ℕ) : ℚ) := by
    have h := Rat.num_div_den r
    simpa [r] using h.symm
  have hq : (n.factorial : ℚ) * (2 : ℚ) ^ popcount n = (u : ℚ) * (2 : ℚ) ^ n := by
    exact_mod_cast heq
  have hseq : seq n = r := by
    rw [hr]
    unfold seq
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact hq
  rw [hseq]

private lemma lcm_den_ne_zero (s : Finset ℕ) : s.lcm (fun i => (seq i).den) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.lcm_insert]
    exact Nat.lcm_ne_zero (seq a).den_nz ih

private lemma leastCommonDenom_unbounded (M : ℕ) :
    ∃ n : ℕ, M < leastCommonDenom seq n := by
  let n : ℕ := 2 ^ (M + 1) - 1
  refine ⟨n, ?_⟩
  have h2 : 2 ≤ 2 ^ (M + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ n := by dsimp [n]; omega
  have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨h1, le_rfl⟩
  have hdvd : (seq n).den ∣ leastCommonDenom seq n := Finset.dvd_lcm hmem
  have hpos : 0 < leastCommonDenom seq n := Nat.pos_of_ne_zero (lcm_den_ne_zero _)
  have hle : (seq n).den ≤ leastCommonDenom seq n := Nat.le_of_dvd hpos hdvd
  rw [seq_den, popcount_pow_two_sub_one] at hle
  have hlt : M < 2 ^ (M + 1) := lt_trans (Nat.lt_succ_self M) Nat.lt_two_pow_self
  omega

private lemma leastCommonDenom_le (n : ℕ) : leastCommonDenom seq n ≤ n + 1 := by
  by_cases hn : n = 0
  · subst hn
    simp [leastCommonDenom]
  · have h1 : 1 ≤ n := by omega
    have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h1⟩⟩
    let K : ℕ := (Finset.Icc 1 n).sup popcount
    obtain ⟨i₀, hi₀, hK⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 n) hne popcount
    have hdvd : leastCommonDenom seq n ∣ 2 ^ K := by
      apply Finset.lcm_dvd
      intro i hi
      rw [seq_den]
      exact Nat.pow_dvd_pow 2 (Finset.le_sup (f := popcount) hi)
    have hle1 : leastCommonDenom seq n ≤ 2 ^ K := Nat.le_of_dvd (by positivity) hdvd
    have hle2 : 2 ^ K ≤ i₀ + 1 := by
      rw [show K = popcount i₀ from hK]
      exact pow_popcount_le i₀
    have hi₀n : i₀ ≤ n := (Finset.mem_Icc.mp hi₀).2
    omega

private lemma quadratic_le_one_add_pow (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ + (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      cases n with
      | zero => simp
      | succ k =>
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast
        nlinarith
    have hmul :
        (1 + (n : ℝ) * δ + (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) ≤
          (1 + δ) ^ (n + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hcub : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 3 := by
      have : 0 ≤ δ ^ 3 := pow_nonneg hδ 3
      nlinarith
    push_cast
    nlinarith

private lemma leastCommonDenom_subexp (c : ℝ) (hc : 1 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (leastCommonDenom seq n : ℝ) < c ^ n := by
  set δ : ℝ := c - 1
  have hδ : 0 < δ := by linarith
  have hc_eq : c = 1 + δ := by ring
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ ^ 2 + 1)
  refine ⟨max 2 N₀, fun n hn => ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
    have : 2 ≤ n := le_trans (le_max_left 2 N₀) hn
    exact_mod_cast this
  have hnN : (N₀ : ℝ) ≤ (n : ℝ) := by
    have : N₀ ≤ n := le_trans (le_max_right 2 N₀) hn
    exact_mod_cast this
  have hgt : 2 / δ ^ 2 + 1 < (n : ℝ) := lt_of_lt_of_le hN₀ hnN
  have hδ2 : 0 < δ ^ 2 := by positivity
  have h2lt : 2 < ((n : ℝ) - 1) * δ ^ 2 := by
    have hsub : 2 / δ ^ 2 < (n : ℝ) - 1 := by linarith
    have := (div_lt_iff₀ hδ2).mp hsub
    linarith
  have hnlt : (n : ℝ) < (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 := by
    nlinarith
  have hle_lcd : (leastCommonDenom seq n : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast leastCommonDenom_le n
  have hpow := quadratic_le_one_add_pow δ hδ.le n
  rw [← hc_eq] at hpow
  nlinarith

end MO354276Proof

theorem OMA.solution : type_of% @OMA.S_mo_354276.main :=
  ⟨MO354276Proof.seq,
    MO354276Proof.seq_isHolonomic,
    MO354276Proof.leastCommonDenom_unbounded,
    MO354276Proof.leastCommonDenom_subexp⟩
