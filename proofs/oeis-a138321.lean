import OMAStatements.S_oeis_a138321

namespace OMA.Solution_oeis_a138321

private noncomputable def F (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, if Squarefree k then 1 / (Nat.totient k : ℝ) else 0

private noncomputable def H (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ)

private noncomputable def B3MinusGamma : ℝ :=
  ∑' p : Nat.Primes, Real.log ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))


/-- Local factor of the multiplicative correction `g` with `μ²/φ = (1/id) * g`. -/
noncomputable def gLoc (p k : ℕ) : ℝ :=
  if k = 1 then 1 / ((p : ℝ) * ((p : ℝ) - 1))
  else if k = 2 then -1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0

/-- The multiplicative function `g`: `g(p) = 1/(p(p-1))`, `g(p^2) = -1/(p(p-1))`,
`g(p^k) = 0` for `k ≥ 3`, and `g 0 = 0`. -/
noncomputable def g (d : ℕ) : ℝ :=
  if d = 0 then 0 else d.factorization.prod gLoc

private noncomputable def A_lhs : ArithmeticFunction ℝ :=
  ⟨fun k => if Squarefree k then 1 / (Nat.totient k : ℝ) else 0, by simp⟩


private theorem A_lhs_apply (k : ℕ) :
    A_lhs k = if Squarefree k then 1 / (Nat.totient k : ℝ) else 0 := rfl


private noncomputable def A_g : ArithmeticFunction ℝ :=
  ⟨g, by simp [g]⟩


private theorem A_g_apply (d : ℕ) : A_g d = g d := rfl


private noncomputable def A_inv : ArithmeticFunction ℝ :=
  ⟨fun k => 1 / (k : ℝ), by simp⟩


private theorem A_inv_apply (k : ℕ) : A_inv k = 1 / (k : ℝ) := rfl


private theorem A_lhs_isMultiplicative : A_lhs.IsMultiplicative := by
  refine ⟨by simp [A_lhs_apply], fun {m n} hmn => ?_⟩
  simp only [A_lhs_apply, Nat.squarefree_mul hmn, Nat.totient_mul hmn]
  by_cases hm : Squarefree m <;> by_cases hn : Squarefree n <;> simp [hm, hn, mul_comm]


private theorem A_inv_isMultiplicative : A_inv.IsMultiplicative := by
  refine ⟨by simp [A_inv_apply], fun {m n} _ => ?_⟩
  simp only [A_inv_apply, Nat.cast_mul]
  ring


private theorem A_g_one : g 1 = 1 := by
  simp [g]


private theorem A_g_isMultiplicative : A_g.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [A_g_apply, A_g_one], fun {m n} hm hn hmn => ?_⟩
  simp only [A_g_apply, g, if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn]
  simp only [Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_mul hm hn]
  rw [Finset.prod_union hmn.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpn : p ∉ n.primeFactors := Finset.disjoint_left.mp hmn.disjoint_primeFactors hp
    have hnf : n.factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hpn
    rw [Nat.factorization_mul hm hn, Finsupp.coe_add, Pi.add_apply, hnf, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpm : p ∉ m.primeFactors := Finset.disjoint_right.mp hmn.disjoint_primeFactors hp
    have hmf : m.factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hpm
    rw [Nat.factorization_mul hm hn, Finsupp.coe_add, Pi.add_apply, hmf, zero_add]


private theorem A_g_prime_pow {p j : ℕ} (hp : p.Prime) (hj : j ≠ 0) :
    g (p ^ j) = gLoc p j := by
  rw [g, if_neg (pow_ne_zero j hp.ne_zero), hp.factorization_pow]
  simp [Finsupp.prod, Finsupp.support_single, hj]


private theorem A_g_prime {p : ℕ} (hp : p.Prime) :
    g p = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  simpa [gLoc] using A_g_prime_pow hp one_ne_zero


private theorem A_g_prime_sq {p : ℕ} (hp : p.Prime) :
    g (p ^ 2) = -1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  rw [A_g_prime_pow hp (by omega), gLoc, if_neg (by omega), if_pos rfl]


private theorem A_g_prime_pow_ge_three {p j : ℕ} (hp : p.Prime) (hj : 3 ≤ j) :
    g (p ^ j) = 0 := by
  rw [A_g_prime_pow hp (by omega), gLoc, if_neg (by omega), if_neg (by omega)]


private theorem A_lhs_eq_mul_prime_pow (p i : ℕ) (hp : p.Prime) :
    A_lhs (p ^ i) = (A_g * A_inv) (p ^ i) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun a b => A_g a * A_inv b),
    Nat.sum_divisors_prime_pow hp]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  by_cases hi0 : i = 0
  · subst hi0
    simp [A_lhs_apply, A_g_apply, A_inv_apply, A_g_one]
  · by_cases hi1 : i = 1
    · subst hi1
      rw [pow_one, A_lhs_apply, if_pos hp.squarefree, Nat.totient_prime hp,
        Nat.cast_sub hp.one_le, Nat.cast_one]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      rw [pow_zero, Nat.div_one, pow_one, Nat.div_self hp.pos]
      rw [A_g_apply, A_g_apply, A_inv_apply, A_inv_apply, A_g_one, A_g_prime hp]
      rw [Nat.cast_one]
      field_simp
      ring
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ i)
      have hnsq : ¬ Squarefree (p ^ (k + 2)) := by
        rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
        omega
      rw [A_lhs_apply, if_neg hnsq]
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      have hzero : ∑ x ∈ Finset.range k,
          A_g (p ^ (x + 3)) * A_inv (p ^ (k + 2) / p ^ (x + 3)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [A_g_apply, A_g_prime_pow_ge_three hp (by omega), zero_mul]
      rw [hzero, zero_add]
      have hd0 : p ^ (k + 2) / p ^ 0 = p ^ (k + 2) := by simp
      have hd1 : p ^ (k + 2) / p ^ 1 = p ^ (k + 1) := by
        rw [Nat.pow_div (by omega) hp.pos]
        rfl
      have hd2 : p ^ (k + 2) / p ^ 2 = p ^ k := by
        rw [Nat.pow_div (by omega) hp.pos]
        simp
      rw [hd0, hd1, hd2, pow_zero, pow_one]
      rw [A_g_apply, A_g_apply, A_g_apply, A_inv_apply, A_inv_apply, A_inv_apply]
      rw [A_g_one, A_g_prime hp, A_g_prime_sq hp]
      push_cast
      field_simp
      ring


private theorem A_lhs_eq_mul : A_lhs = A_g * A_inv :=
  (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
    A_lhs A_lhs_isMultiplicative (A_g * A_inv)
    (A_g_isMultiplicative.mul A_inv_isMultiplicative)).mpr A_lhs_eq_mul_prime_pow


private theorem A_Icc_eq_Ioc (m : ℕ) : Finset.Icc 1 m = Finset.Ioc 0 m := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega


theorem F_eq_sum (n : ℕ) : F n = ∑ d ∈ Finset.Icc 1 n, g d * H (n / d) := by
  have hF : F n = ∑ k ∈ Finset.Ioc 0 n, A_lhs k := by
    rw [F, A_Icc_eq_Ioc]
    rfl
  rw [hF, A_lhs_eq_mul, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, ← A_Icc_eq_Ioc]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [A_g_apply, A_inv_apply, H, A_Icc_eq_Ioc]


noncomputable def B1_h (d : ℕ) : ℝ :=
  |g d| * (d : ℝ) ^ (1 / 4 : ℝ)


lemma B1_h_zero : B1_h 0 = 0 := by
  simp [B1_h, g]


lemma B1_h_nonneg (d : ℕ) : 0 ≤ B1_h d := by
  unfold B1_h
  positivity


lemma B1_h_one : B1_h 1 = 1 := by
  simp [B1_h, g]


lemma B1_g_mul {m n : ℕ} (hmn : Nat.Coprime m n) : g (m * n) = g m * g n := by
  by_cases hm : m = 0
  · subst hm; simp [g]
  by_cases hn : n = 0
  · subst hn; simp [g]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [g, hm, hn, hmn0, ↓reduceIte, Finsupp.prod]
  rw [Nat.factorization_mul hm hn]
  have hsupp : (m.factorization + n.factorization).support =
      m.factorization.support ∪ n.factorization.support := by
    ext p
    simp only [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply]
    omega
  have hdisj : Disjoint m.factorization.support n.factorization.support := by
    simpa [Nat.support_factorization] using hmn.disjoint_primeFactors
  rw [hsupp, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpn : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hp)
    simp [hpn]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpm : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hp)
    simp [hpm]


lemma B1_h_mul {m n : ℕ} (hmn : Nat.Coprime m n) : B1_h (m * n) = B1_h m * B1_h n := by
  simp only [B1_h, B1_g_mul hmn, abs_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring


lemma B1_g_prime_pow {p : ℕ} (hp : p.Prime) {e : ℕ} (he : e ≠ 0) :
    g (p ^ e) = gLoc p e := by
  have hpe : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  have hfac : (p ^ e).factorization = Finsupp.single p e := by
    rw [Nat.factorization_pow, hp.factorization, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hsupp : (Finsupp.single p e).support = {p} := by
    ext q
    simp [he, eq_comm]
  simp only [g, hpe, ↓reduceIte, Finsupp.prod, hfac, hsupp, Finset.prod_singleton,
    Finsupp.single_eq_same]


lemma B1_h_prime_pow_zero_of_three_le {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 3 ≤ e) :
    B1_h (p ^ e) = 0 := by
  have he0 : e ≠ 0 := by omega
  have he1 : e ≠ 1 := by omega
  have he2 : e ≠ 2 := by omega
  simp [B1_h, B1_g_prime_pow hp he0, gLoc, he1, he2]


lemma B1_h_prime_pow_summable {p : ℕ} (hp : p.Prime) :
    Summable (fun e : ℕ => ‖B1_h (p ^ e)‖) := by
  refine summable_of_ne_finset_zero (s := ({0, 1, 2} : Finset ℕ)) fun e he => ?_
  have he3 : 3 ≤ e := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    omega
  simp [B1_h_prime_pow_zero_of_three_le hp he3]


lemma B1_h_prime_pow_tsum_le {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, B1_h (p ^ e) ≤ Real.exp (4 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
  have htsum : ∑' e : ℕ, B1_h (p ^ e) = B1_h (p ^ 0) + B1_h (p ^ 1) + B1_h (p ^ 2) := by
    rw [tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ))]
    · simp [add_assoc]
    · intro e he
      have he3 : 3 ≤ e := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
        omega
      exact B1_h_prime_pow_zero_of_three_le hp he3
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hden_pos : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
  have h0 : B1_h (p ^ 0) = 1 := by simp [B1_h_one]
  have h1 : B1_h (p ^ 1) = (p : ℝ) ^ (1 / 4 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [B1_h, B1_g_prime_pow hp one_ne_zero, gLoc]
    simp only [↓reduceIte, pow_one]
    rw [abs_of_pos (one_div_pos.mpr hden_pos)]
    ring
  have h2 : B1_h (p ^ 2) = (p : ℝ) ^ (1 / 2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    simp only [B1_h, B1_g_prime_pow hp (by norm_num : (2 : ℕ) ≠ 0), gLoc,
      show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
    have hpow : ((p ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      norm_num
    rw [neg_div, abs_neg, abs_of_pos (one_div_pos.mpr hden_pos), hpow]
    ring
  rw [htsum, h0, h1, h2, add_assoc, ← add_div]
  refine le_trans ?_ (Real.add_one_le_exp (4 / (p : ℝ) ^ (3 / 2 : ℝ)))
  rw [add_comm (4 / (p : ℝ) ^ (3 / 2 : ℝ)) 1]
  refine add_le_add_right ?_ 1
  have h14_le_12 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hden_ge : (p : ℝ) ^ 2 / 2 ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
  have hsplit : (p : ℝ) ^ 2 = (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hp_pos]
    norm_num
  have hnum_le : (p : ℝ) ^ (1 / 4 : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
    linarith
  have hp12_pos : 0 < (p : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hp_pos _
  calc
    ((p : ℝ) ^ (1 / 4 : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ (2 * (p : ℝ) ^ (1 / 2 : ℝ)) / ((p : ℝ) ^ 2 / 2) :=
      div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = 4 * (p : ℝ) ^ (1 / 2 : ℝ) / ((p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [← hsplit]; ring
    _ = 4 / (p : ℝ) ^ (3 / 2 : ℝ) := by
      field_simp [hp12_pos.ne']


lemma B1_sum_range_le (N : ℕ) :
    ∑ d ∈ Finset.range N, B1_h d ≤ Real.exp (∑' n : ℕ, 4 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨hsumm, hhas⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    B1_h_one B1_h_mul (fun hp => B1_h_prime_pow_summable hp) N
  have hIco_sub : ∀ d ∈ Finset.Ico 1 N, d ∈ N.smoothNumbers := by
    intro d hd
    rw [Finset.mem_Ico] at hd
    rw [Nat.mem_smoothNumbers_iff_forall_le]
    exact ⟨by omega, fun p hpd _ _ => lt_of_le_of_lt hpd hd.2⟩
  have hsum_eq : ∑ d ∈ Finset.range N, B1_h d =
      ∑ m ∈ (Finset.Ico 1 N).subtype (· ∈ N.smoothNumbers), B1_h m := by
    rw [Finset.sum_subtype_of_mem B1_h hIco_sub]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hN, B1_h_zero, zero_add]
  have hle_tsum : ∑ m ∈ (Finset.Ico 1 N).subtype (· ∈ N.smoothNumbers), B1_h m ≤
      ∑' m : N.smoothNumbers, B1_h m :=
    hsumm.of_norm.sum_le_tsum _ fun m _ => B1_h_nonneg m
  have hprod_le : ∏ p ∈ N.primesBelow, ∑' e : ℕ, B1_h (p ^ e) ≤
      ∏ p ∈ N.primesBelow, Real.exp (4 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
    refine Finset.prod_le_prod (fun p _ => tsum_nonneg fun e => B1_h_nonneg _) ?_
    intro p hp
    exact B1_h_prime_pow_tsum_le (Nat.prime_of_mem_primesBelow hp)
  have hs4 : Summable (fun n : ℕ => 4 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
    simpa [div_eq_mul_inv] using
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 4
  have hsum_le_tsum : ∑ p ∈ N.primesBelow, 4 / (p : ℝ) ^ (3 / 2 : ℝ) ≤
      ∑' n : ℕ, 4 / (n : ℝ) ^ (3 / 2 : ℝ) :=
    hs4.sum_le_tsum _ fun n _ => by positivity
  calc
    ∑ d ∈ Finset.range N, B1_h d
        = ∑ m ∈ (Finset.Ico 1 N).subtype (· ∈ N.smoothNumbers), B1_h m := hsum_eq
    _ ≤ ∑' m : N.smoothNumbers, B1_h m := hle_tsum
    _ = ∏ p ∈ N.primesBelow, ∑' e : ℕ, B1_h (p ^ e) := hhas.tsum_eq
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (4 / (p : ℝ) ^ (3 / 2 : ℝ)) := hprod_le
    _ = Real.exp (∑ p ∈ N.primesBelow, 4 / (p : ℝ) ^ (3 / 2 : ℝ)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' n : ℕ, 4 / (n : ℝ) ^ (3 / 2 : ℝ)) := Real.exp_le_exp.mpr hsum_le_tsum


theorem g_summable : Summable (fun d : ℕ => |g d| * (1 + Real.log d)) := by
  have hB1 : Summable B1_h := summable_of_sum_range_le B1_h_nonneg B1_sum_range_le
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) (hB1.mul_left 5)
  · rcases eq_or_ne d 0 with rfl | hd
    · simp [g]
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd)
      have hlog : 0 ≤ Real.log d := Real.log_nonneg hd1
      positivity
  · rcases eq_or_ne d 0 with rfl | hd
    · simp [g, B1_h]
    · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd)
      have hy_pos : 0 < (d : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hd_pos _
      have hy1 : 1 ≤ (d : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hd1 (by norm_num)
      have hlog_y : Real.log ((d : ℝ) ^ (1 / 4 : ℝ)) = (1 / 4 : ℝ) * Real.log d :=
        Real.log_rpow hd_pos (1 / 4)
      have hlog_le : Real.log ((d : ℝ) ^ (1 / 4 : ℝ)) ≤ (d : ℝ) ^ (1 / 4 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hy_pos
      have h1_log : 1 + Real.log (d : ℝ) ≤ 5 * (d : ℝ) ^ (1 / 4 : ℝ) := by linarith
      calc
        |g d| * (1 + Real.log d) ≤ |g d| * (5 * (d : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1_log (abs_nonneg _)
        _ = 5 * B1_h d := by simp only [B1_h]; ring


private lemma B2_g_zero : g 0 = 0 := by
  simp [g]


private lemma B2_g_one : g 1 = 1 := by
  simp [g]


private lemma B2_g_mul_coprime {m n : ℕ} (hmn : Nat.Coprime m n) : g (m * n) = g m * g n := by
  by_cases hm : m = 0
  · subst hm
    simp [B2_g_zero]
  by_cases hn : n = 0
  · subst hn
    simp [B2_g_zero]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [g, if_neg hmn0, if_neg hm, if_neg hn]
  rw [Nat.factorization_mul_of_coprime hmn, Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors]


private lemma B2_g_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    g (p ^ e) = if e = 0 then 1 else gLoc p e := by
  rcases eq_or_ne e 0 with rfl | he
  · simp [B2_g_one]
  · have hpe : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
    simp only [g, if_neg hpe, if_neg he, hp.factorization_pow]
    rw [Finsupp.prod, Finsupp.support_single p he, Finset.prod_singleton,
      Finsupp.single_eq_same]


private lemma B2_tsum_g_prime_pow (p : Nat.Primes) :
    ∑' e : ℕ, g ((p : ℕ) ^ e) = 1 := by
  have hsupp : ∀ e : ℕ, e ∉ ({0, 1, 2} : Finset ℕ) → g ((p : ℕ) ^ e) = 0 := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    rw [B2_g_prime_pow p.prop]
    simp [gLoc, he.1, he.2.1, he.2.2]
  rw [tsum_eq_sum hsupp]
  have h012 : ∑ e ∈ ({0, 1, 2} : Finset ℕ), g ((p : ℕ) ^ e) =
      g ((p : ℕ) ^ 0) + (g ((p : ℕ) ^ 1) + g ((p : ℕ) ^ 2)) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [h012, B2_g_prime_pow p.prop 0, B2_g_prime_pow p.prop 1, B2_g_prime_pow p.prop 2]
  simp only [↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, gLoc, OfNat.ofNat_ne_one]
  ring


private lemma B2_tsum_abs_g_prime_pow {p : ℕ} (hp : p.Prime) :
    Summable (fun e : ℕ => ‖|g (p ^ e)|‖) ∧
      ∑' e : ℕ, |g (p ^ e)| = 1 + 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hsupp : ∀ e : ℕ, e ∉ ({0, 1, 2} : Finset ℕ) → |g (p ^ e)| = 0 := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    rw [B2_g_prime_pow hp]
    simp [gLoc, he.1, he.2.1, he.2.2]
  have hp_pos : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    nlinarith
  constructor
  · refine summable_of_ne_finset_zero (s := ({0, 1, 2} : Finset ℕ)) fun e he => ?_
    simp [hsupp e he]
  · rw [tsum_eq_sum hsupp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    rw [B2_g_prime_pow hp 0, B2_g_prime_pow hp 1, B2_g_prime_pow hp 2]
    simp only [↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, gLoc, OfNat.ofNat_ne_one]
    rw [abs_one, abs_of_pos (div_pos one_pos hp_pos), neg_div, abs_neg,
      abs_of_pos (div_pos one_pos hp_pos)]
    ring


private lemma B2_sum_Ico_inv_mul_pred (M : ℕ) :
    ∑ n ∈ Finset.Ico 2 (M + 2), 1 / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 2 = k + 2 + 1 from rfl, Finset.sum_Ico_succ_top (by omega), ih]
    push_cast
    have hsub : (k : ℝ) + 2 - 1 = (k : ℝ) + 1 := by ring
    rw [hsub]
    field_simp
    ring


private lemma B2_prod_primesBelow_abs_g_le (N : ℕ) :
    ∏ p ∈ N.primesBelow, ∑' e : ℕ, |g (p ^ e)| ≤ Real.exp 2 := by
  have hprod : ∏ p ∈ N.primesBelow, ∑' e : ℕ, |g (p ^ e)| =
      ∏ p ∈ N.primesBelow, (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    exact (B2_tsum_abs_g_prime_pow (Nat.prime_of_mem_primesBelow hp)).2
  rw [hprod]
  have hle_exp : ∏ p ∈ N.primesBelow, (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      ∏ p ∈ N.primesBelow, Real.exp (2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
      have : 0 ≤ 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        apply div_nonneg (by norm_num)
        nlinarith
      linarith
    · rw [add_comm]
      exact Real.add_one_le_exp _
  refine hle_exp.trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp]
  have hsub : N.primesBelow ⊆ Finset.Ico 2 (N + 2) := by
    intro p hp
    rw [Finset.mem_Ico]
    exact ⟨(Nat.prime_of_mem_primesBelow hp).two_le,
      (Nat.lt_of_mem_primesBelow hp).trans (by omega)⟩
  have hsum_le : ∑ p ∈ N.primesBelow, 2 / ((p : ℝ) * ((p : ℝ) - 1)) =
      2 * ∑ p ∈ N.primesBelow, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hsum_le]
  have hIco : ∑ p ∈ N.primesBelow, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ n ∈ Finset.Ico 2 (N + 2), 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
    rw [Finset.mem_Ico] at hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    apply div_nonneg (by norm_num)
    nlinarith
  have hIco_val : ∑ n ∈ Finset.Ico 2 (N + 2), 1 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
    rw [B2_sum_Ico_inv_mul_pred]
    have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
    linarith
  linarith


private lemma B2_summable_norm_g : Summable (fun d : ℕ => ‖g d‖) := by
  have hsum_abs : Summable (fun d : ℕ => |g d|) := by
    refine summable_of_sum_le (c := Real.exp 2) (fun d => abs_nonneg (g d)) fun s => ?_
    let N : ℕ := s.sup id + 1
    have hs_mem : ∀ m ∈ s, m ≠ 0 → m ∈ N.smoothNumbers := by
      intro m hm hm0
      refine ⟨hm0, fun p hp => ?_⟩
      have hpm : p ≤ m := Nat.le_of_mem_primeFactorsList hp
      have hms : m ≤ s.sup id := Finset.le_sup (f := id) hm
      omega
    have hsm := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      (f := fun d => |g d|) (by simp [B2_g_one])
      (fun {m n} hmn => by rw [B2_g_mul_coprime hmn, abs_mul])
      (fun {p} hp => (B2_tsum_abs_g_prime_pow hp).1) N).2
    have hsum_eq : ∑ m ∈ s, |g m| = ∑ m ∈ s.subtype (· ∈ N.smoothNumbers), |g m.1| := by
      have hsf : ∑ m ∈ s.subtype (· ∈ N.smoothNumbers), |g m.1| =
          ∑ m ∈ s with m ∈ N.smoothNumbers, |g m| :=
        Finset.sum_subtype_eq_sum_filter (s := s) (fun m => |g m|)
      rw [hsf]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ s) fun m hm hmn => ?_
      simp only [Finset.mem_filter, not_and] at hmn
      have hm0 : m = 0 := by
        by_contra hne
        exact hmn hm (hs_mem m hm hne)
      subst hm0
      simp [B2_g_zero]
    rw [hsum_eq]
    have hle := sum_le_hasSum (s.subtype (· ∈ N.smoothNumbers)) (fun x _ => abs_nonneg (g x.1)) hsm
    exact hle.trans (B2_prod_primesBelow_abs_g_le N)
  simpa only [Real.norm_eq_abs] using hsum_abs


theorem g_hasSum_one : HasSum g 1 := by
  have heuler := EulerProduct.eulerProduct_tprod B2_g_one B2_g_mul_coprime
    B2_summable_norm_g B2_g_zero
  have htsum : ∑' d : ℕ, g d = 1 := by
    rw [← heuler]
    simp_rw [B2_tsum_g_prime_pow]
    exact tprod_one
  rw [← htsum]
  exact B2_summable_norm_g.of_norm.hasSum


lemma B3_g_zero : g 0 = 0 := by
  simp [g]


lemma B3_g_eq_zero_of_three_le (q d : ℕ) (hd : 3 ≤ d.factorization q) : g d = 0 := by
  by_cases hd0 : d = 0
  · simp [g, hd0]
  · simp only [g, hd0, ↓reduceIte, Finsupp.prod]
    have hq_mem : q ∈ d.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
    refine Finset.prod_eq_zero hq_mem ?_
    simp [gLoc, show d.factorization q ≠ 1 by omega, show d.factorization q ≠ 2 by omega]


lemma B3_factorization_mul_prime_pow {q k m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m) :
    (q ^ k * m).factorization q = k := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero q)
  rw [Nat.factorization_mul (pow_ne_zero k hq.ne_zero) hm0, Finsupp.coe_add, Pi.add_apply,
    hq.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm,
    add_zero]


lemma B3_g_mul_prime_pow {q k m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m) :
    g (q ^ k * m) = (if k = 0 then 1 else gLoc q k) * g m := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero q)
  have hpow0 : q ^ k ≠ 0 := pow_ne_zero k hq.ne_zero
  have hmul0 : q ^ k * m ≠ 0 := mul_ne_zero hpow0 hm0
  simp only [g, hmul0, hm0, ↓reduceIte]
  rw [Nat.factorization_mul hpow0 hm0, hq.factorization_pow]
  by_cases hk : k = 0
  · subst hk
    simp
  · have hdisj : Disjoint (Finsupp.single q k).support m.factorization.support := by
      rw [Finsupp.support_single q hk, Finset.disjoint_singleton_left,
        Finsupp.mem_support_iff, Nat.factorization_eq_zero_of_not_dvd hm]
      simp
    rw [Finsupp.prod_add_index_of_disjoint hdisj]
    simp only [hk, ↓reduceIte]
    congr 1
    rw [Finsupp.prod, Finsupp.support_single q hk, Finset.prod_singleton,
      Finsupp.single_eq_same]


lemma B3_summable_abs_g : Summable (fun d : ℕ => |g d|) := by
  refine g_summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun d => ?_)
  by_cases hd : d = 0
  · subst hd
    simp [B3_g_zero]
  · have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)


lemma B3_summable_g : Summable g :=
  Summable.of_norm (by simpa [Real.norm_eq_abs] using B3_summable_abs_g)


lemma B3_summable_abs_g_log : Summable (fun d : ℕ => |g d| * Real.log d) := by
  refine g_summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
  · by_cases hd : d = 0
    · subst hd
      simp [B3_g_zero]
    · have hlog : 0 ≤ Real.log (d : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)
      exact mul_nonneg (abs_nonneg _) hlog
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)


lemma B3_summable_g_log : Summable (fun d : ℕ => g d * Real.log d) := by
  refine Summable.of_norm ?_
  have heq : (fun d : ℕ => ‖g d * Real.log (d : ℝ)‖) = (fun d : ℕ => |g d| * Real.log (d : ℝ)) := by
    ext d
    by_cases hd : d = 0
    · subst hd
      simp [B3_g_zero]
    · have hlog : 0 ≤ Real.log (d : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog]
  rw [heq]
  exact B3_summable_abs_g_log


lemma B3_tsum_primes_eq_log (d : ℕ) :
    (∑' p : Nat.Primes, (d.factorization (p : ℕ) : ℝ) * Real.log (p : ℝ)) = Real.log d := by
  by_cases hd : d = 0
  · subst hd
    simp
  · have hprod : (d : ℝ) = ∏ q ∈ d.factorization.support, (q : ℝ) ^ (d.factorization q) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_factorization_pow_eq_self hd)
      simpa [Finsupp.prod] using h.symm
    have hlog : Real.log (d : ℝ) =
        ∑ q ∈ d.factorization.support, (d.factorization q : ℝ) * Real.log (q : ℝ) := by
      rw [hprod, Real.log_prod]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [Real.log_pow]
      · intro q hq
        rw [Nat.support_factorization] at hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hqp.ne_zero)
    let s : Finset Nat.Primes :=
      d.factorization.support.preimage Subtype.val Subtype.val_injective.injOn
    rw [tsum_eq_sum (s := s), hlog]
    · refine Finset.sum_preimage Subtype.val d.factorization.support Subtype.val_injective.injOn
        (fun q => (d.factorization q : ℝ) * Real.log (q : ℝ)) ?_
      intro q hq hnot
      exfalso
      apply hnot
      rw [Nat.support_factorization] at hq
      exact ⟨⟨q, Nat.prime_of_mem_primeFactors hq⟩, rfl⟩
    · intro p hp
      have hp_not : (p : ℕ) ∉ d.factorization.support := fun hmem =>
        hp (Finset.mem_preimage.mpr hmem)
      rw [Finsupp.notMem_support_iff.mp hp_not]
      simp


lemma B3_tsum_split_prime (q : ℕ) (hq : q.Prime) (f : ℕ → ℝ)
    (hf_summ : Summable f) (hf_zero : f 0 = 0)
    (hf_ge3 : ∀ d, 3 ≤ d.factorization q → f d = 0) :
    (∑' d : ℕ, f d) =
      ∑' m : { m : ℕ // ¬ q ∣ m }, (f m.1 + f (q * m.1) + f (q ^ 2 * m.1)) := by
  let S : Set ℕ := { d : ℕ | d ≠ 0 ∧ d.factorization q ≤ 2 }
  let M := { m : ℕ // ¬ q ∣ m }
  have hsupp : Function.support f ⊆ S := by
    intro d hd
    refine ⟨?_, ?_⟩
    · intro h0
      exact hd (h0 ▸ hf_zero)
    · by_contra hgt
      exact hd (hf_ge3 d (by omega))
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  change (∑' d : S, f d.1) = _
  let e : Fin 3 × M ≃ S :=
    { toFun := fun ⟨k, m⟩ =>
        ⟨q ^ (k : ℕ) * m.1,
          mul_ne_zero (pow_ne_zero _ hq.ne_zero) (fun hm => m.2 (hm ▸ dvd_zero q)),
          by
            rw [B3_factorization_mul_prime_pow hq m.2]
            omega⟩
      invFun := fun d =>
        (⟨d.1.factorization q, by have := d.2.2; omega⟩,
          ⟨d.1 / q ^ d.1.factorization q, Nat.not_dvd_ordCompl hq d.2.1⟩)
      left_inv := fun ⟨k, m⟩ => by
        refine Prod.ext (Fin.ext ?_) (Subtype.ext ?_)
        · dsimp
          exact B3_factorization_mul_prime_pow hq m.2
        · dsimp
          rw [B3_factorization_mul_prime_pow hq m.2,
            Nat.mul_div_right _ (pow_pos hq.pos _)]
      right_inv := fun d => by
        exact Subtype.ext (Nat.ordProj_mul_ordCompl_eq_self d.1 q) }
  have hfS : Summable (fun d : S => f d.1) := hf_summ.comp_injective Subtype.val_injective
  have hfe : Summable (fun km : Fin 3 × M => f (e km).1) := (Equiv.summable_iff e).mpr hfS
  rw [← Equiv.tsum_eq e (fun d : S => f d.1), hfe.tsum_prod, tsum_fintype, Fin.sum_univ_three]
  have hsumm_k : ∀ k : Fin 3, Summable (fun m : M => f (e (k, m)).1) := fun k =>
    hfe.comp_injective (Prod.mk_right_injective k)
  rw [← (hsumm_k 0).tsum_add (hsumm_k 1), ← ((hsumm_k 0).add (hsumm_k 1)).tsum_add (hsumm_k 2)]
  congr 1
  ext m
  simp [e]


noncomputable def B3_term (d : ℕ) (p : Nat.Primes) : ℝ :=
  g d * ((d.factorization (p : ℕ) : ℝ) * Real.log (p : ℝ))


lemma B3_term_summable : Summable (Function.uncurry B3_term) := by
  refine Summable.of_norm ?_
  have hnonneg : 0 ≤ (fun x : ℕ × Nat.Primes => ‖Function.uncurry B3_term x‖) :=
    fun _ => norm_nonneg _
  rw [summable_prod_of_nonneg hnonneg]
  refine ⟨fun d => ?_, ?_⟩
  · simp only [Function.uncurry_apply_pair]
    let s : Finset Nat.Primes :=
      d.factorization.support.preimage Subtype.val Subtype.val_injective.injOn
    refine summable_of_ne_finset_zero (s := s) fun p hp => ?_
    have hp_not : (p : ℕ) ∉ d.factorization.support := fun hmem =>
      hp (Finset.mem_preimage.mpr hmem)
    simp [B3_term, Finsupp.notMem_support_iff.mp hp_not]
  · simp only [Function.uncurry_apply_pair]
    have heq : (fun d : ℕ => ∑' p : Nat.Primes, ‖B3_term d p‖) =
        (fun d : ℕ => |g d| * Real.log d) := by
      ext d
      have hnorm : (fun p : Nat.Primes => ‖B3_term d p‖) =
          (fun p : Nat.Primes => |g d| * ((d.factorization (p : ℕ) : ℝ) * Real.log (p : ℝ))) := by
        ext p
        have hlogp : 0 ≤ Real.log ((p : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast p.2.one_lt.le)
        have hfac : 0 ≤ (d.factorization (p : ℕ) : ℝ) := Nat.cast_nonneg _
        simp only [B3_term, Real.norm_eq_abs, abs_mul]
        rw [abs_of_nonneg hfac, abs_of_nonneg hlogp]
      rw [hnorm, tsum_mul_left, B3_tsum_primes_eq_log d]
    rw [heq]
    exact B3_summable_abs_g_log


lemma B3_tsum_not_dvd_g_eq_one (q : ℕ) (hq : q.Prime) :
    (∑' m : { m : ℕ // ¬ q ∣ m }, g m.1) = 1 := by
  have hsplit := B3_tsum_split_prime q hq g B3_summable_g B3_g_zero (B3_g_eq_zero_of_three_le q)
  have hsum_eq :
      (∑' m : { m : ℕ // ¬ q ∣ m }, (g m.1 + g (q * m.1) + g (q ^ 2 * m.1))) =
        ∑' m : { m : ℕ // ¬ q ∣ m }, g m.1 := by
    congr 1
    ext m
    have h1 : g (q * m.1) = gLoc q 1 * g m.1 := by
      simpa [pow_one] using B3_g_mul_prime_pow (k := 1) hq m.2
    have h2 : g (q ^ 2 * m.1) = gLoc q 2 * g m.1 := B3_g_mul_prime_pow (k := 2) hq m.2
    rw [h1, h2]
    simp only [gLoc, ↓reduceIte, OfNat.ofNat_ne_one]
    ring
  rw [← hsum_eq, ← hsplit, g_hasSum_one.tsum_eq]


lemma B3_tsum_term_prime (p : Nat.Primes) :
    (∑' d : ℕ, B3_term d p) = -(Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hq : (p : ℕ).Prime := p.2
  have hi : Function.Injective (fun d : ℕ => (d, p)) := fun _ _ hab => (Prod.mk.inj hab).1
  have hsumm_p : Summable (fun d : ℕ => B3_term d p) :=
    B3_term_summable.comp_injective (i := fun d : ℕ => (d, p)) hi
  have hzero : B3_term 0 p = 0 := by simp [B3_term, B3_g_zero]
  have hge3 : ∀ d, 3 ≤ d.factorization (p : ℕ) → B3_term d p = 0 := fun d hd => by
    simp [B3_term, B3_g_eq_zero_of_three_le (p : ℕ) d hd]
  rw [B3_tsum_split_prime (p : ℕ) hq (fun d => B3_term d p) hsumm_p hzero hge3]
  have hsimp :
      (∑' m : { m : ℕ // ¬ (p : ℕ) ∣ m },
        (B3_term m.1 p + B3_term ((p : ℕ) * m.1) p + B3_term ((p : ℕ) ^ 2 * m.1) p)) =
      ∑' m : { m : ℕ // ¬ (p : ℕ) ∣ m },
        (-(Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) * g m.1 := by
    congr 1
    ext m
    have hf0 : m.1.factorization (p : ℕ) = 0 := Nat.factorization_eq_zero_of_not_dvd m.2
    have hf1 : ((p : ℕ) * m.1).factorization (p : ℕ) = 1 := by
      simpa [pow_one] using B3_factorization_mul_prime_pow (k := 1) hq m.2
    have hf2 : ((p : ℕ) ^ 2 * m.1).factorization (p : ℕ) = 2 :=
      B3_factorization_mul_prime_pow (k := 2) hq m.2
    have hg1 : g ((p : ℕ) * m.1) = gLoc (p : ℕ) 1 * g m.1 := by
      simpa [pow_one] using B3_g_mul_prime_pow (k := 1) hq m.2
    have hg2 : g ((p : ℕ) ^ 2 * m.1) = gLoc (p : ℕ) 2 * g m.1 :=
      B3_g_mul_prime_pow (k := 2) hq m.2
    simp only [B3_term]
    rw [hf0, hf1, hf2, hg1, hg2]
    simp only [gLoc, ↓reduceIte, OfNat.ofNat_ne_one, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, zero_mul, mul_zero, zero_add]
    ring
  rw [hsimp, tsum_mul_left, B3_tsum_not_dvd_g_eq_one (p : ℕ) hq, mul_one]


theorem g_log_hasSum : HasSum (fun d : ℕ => g d * Real.log d) (-B3MinusGamma) := by
  have htsum : (∑' d : ℕ, g d * Real.log d) = -B3MinusGamma := by
    have hinner : (fun d : ℕ => g d * Real.log d) = (fun d : ℕ => ∑' p : Nat.Primes, B3_term d p) := by
      ext d
      simp only [B3_term, tsum_mul_left, B3_tsum_primes_eq_log d]
    rw [hinner, ← B3_term_summable.tsum_comm]
    have houter : (fun p : Nat.Primes => ∑' d : ℕ, B3_term d p) =
        (fun p : Nat.Primes => -(Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) := by
      ext p
      exact B3_tsum_term_prime p
    rw [houter, tsum_neg]
    rfl
  rw [← htsum]
  exact B3_summable_g_log.hasSum


lemma C_H_eq_harmonic (n : ℕ) : H n = (harmonic n : ℝ) := by
  simp [H, harmonic_eq_sum_Icc, one_div]


lemma C_H_zero : H 0 = 0 := by
  simp [H]


lemma C_H_mono {m n : ℕ} (h : m ≤ n) : H m ≤ H n := by
  unfold H
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) ?_
  intro k _ _
  positivity


lemma C_g_zero : g 0 = 0 := by
  simp [g]


lemma C_mul_H_div_eq_zero {n d : ℕ} (hd : d ∉ Finset.Icc 1 n) : g d * H (n / d) = 0 := by
  simp only [Finset.mem_Icc, not_and, not_le] at hd
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp [C_g_zero]
  · have hnd : n / d = 0 := Nat.div_eq_of_lt (hd hd_pos)
    simp [hnd, C_H_zero]


lemma C_summable_mul_H_div (n : ℕ) : Summable (fun d : ℕ => g d * H (n / d)) :=
  summable_of_ne_finset_zero (s := Finset.Icc 1 n) (fun _ h => C_mul_H_div_eq_zero h)


lemma C_F_eq_tsum (n : ℕ) : F n = ∑' d : ℕ, g d * H (n / d) := by
  rw [F_eq_sum n, tsum_eq_sum (s := Finset.Icc 1 n) (fun _ h => C_mul_H_div_eq_zero h)]


lemma C_F_sub_H_eq_tsum (n : ℕ) : F n - H n = ∑' d : ℕ, g d * (H (n / d) - H n) := by
  have hH : H n = ∑' d : ℕ, g d * H n := by
    rw [tsum_mul_right, g_hasSum_one.tsum_eq, one_mul]
  calc
    F n - H n = (∑' d : ℕ, g d * H (n / d)) - (∑' d : ℕ, g d * H n) := by
      rw [C_F_eq_tsum n]
      nth_rw 1 [hH]
    _ = ∑' d : ℕ, g d * (H (n / d) - H n) := by
      rw [← (C_summable_mul_H_div n).tsum_sub (g_hasSum_one.summable.mul_right (H n))]
      simp_rw [mul_sub]


lemma C_abs_H_div_sub_H_le (n d : ℕ) (hd : 1 ≤ d) :
    |H (n / d) - H n| ≤ 1 + Real.log d := by
  have hle : H (n / d) ≤ H n := C_H_mono (Nat.div_le_self n d)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.zero_div, C_H_zero, sub_self]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith [Real.log_nonneg hd1]
  · by_cases hnd : n < d
    · have hdiv0 : n / d = 0 := Nat.div_eq_of_lt hnd
      rw [hdiv0, C_H_zero, sub_zero, C_H_eq_harmonic]
      have hH : (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) := harmonic_le_one_add_log n
      have hlog : Real.log (n : ℝ) ≤ Real.log (d : ℝ) :=
        Real.log_le_log (by exact_mod_cast hn_pos) (by exact_mod_cast hnd.le)
      linarith
    · rw [C_H_eq_harmonic n, C_H_eq_harmonic (n / d)]
      have h1 : (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) := harmonic_le_one_add_log n
      have h2 : Real.log ((n / d + 1 : ℕ) : ℝ) ≤ (harmonic (n / d) : ℝ) :=
        log_add_one_le_harmonic (n / d)
      have hnat : n < d * (n / d + 1) := Nat.lt_mul_div_succ n hd
      have hreal : (n : ℝ) ≤ (d : ℝ) * ((n / d + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat.le
      have hlog : Real.log (n : ℝ) ≤
          Real.log ((d : ℝ) * ((n / d + 1 : ℕ) : ℝ)) :=
        Real.log_le_log (by exact_mod_cast hn_pos) hreal
      rw [Real.log_mul (by positivity) (by positivity)] at hlog
      linarith


lemma C_norm_bound (n d : ℕ) :
    ‖g d * (H (n / d) - H n)‖ ≤ |g d| * (1 + Real.log d) := by
  rw [Real.norm_eq_abs, abs_mul]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp [C_g_zero]
  · exact mul_le_mul_of_nonneg_left (C_abs_H_div_sub_H_le n d hd_pos) (abs_nonneg _)


lemma C_tendsto_div_atTop (d : ℕ) (hd : 1 ≤ d) :
    Filter.Tendsto (fun n : ℕ => n / d) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b * d, fun n hn => ?_⟩
  exact (Nat.le_div_iff_mul_le hd).mpr hn


lemma C_tendsto_div_cast (d : ℕ) (hd : 1 ≤ d) :
    Filter.Tendsto (fun n : ℕ => ((n / d : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds ((d : ℝ)⁻¹)) := by
  have h_lower :
      Filter.Tendsto (fun n : ℕ => (d : ℝ)⁻¹ - (n : ℝ)⁻¹) Filter.atTop (nhds ((d : ℝ)⁻¹)) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hlt : n < d * (n / d) + d := by
      have hmod := Nat.div_add_mod n d
      have hmlt := Nat.mod_lt n hd
      omega
    have hreal : (n : ℝ) - (d : ℝ) ≤ (d : ℝ) * ((n / d : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ (d : ℝ) * ((n / d : ℕ) : ℝ) + (d : ℝ) := by exact_mod_cast hlt.le
      linarith
    have h_eq1 : ((d : ℝ)⁻¹ - (n : ℝ)⁻¹) * ((d : ℝ) * (n : ℝ)) = (n : ℝ) - (d : ℝ) := by
      field_simp
    have h_eq2 : (((n / d : ℕ) : ℝ) / (n : ℝ)) * ((d : ℝ) * (n : ℝ)) =
        (d : ℝ) * ((n / d : ℕ) : ℝ) := by
      field_simp
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < (d : ℝ) * (n : ℝ) by positivity)
    linarith [h_eq1, h_eq2, hreal]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hle : (d : ℝ) * ((n / d : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.mul_div_le n d
    rw [div_le_iff₀ hn_pos, inv_mul_eq_div, le_div_iff₀ hd_pos]
    linarith


lemma C_tendsto_H_div_sub_H (d : ℕ) (hd : 1 ≤ d) :
    Filter.Tendsto (fun n : ℕ => H (n / d) - H n) Filter.atTop (nhds (-Real.log d)) := by
  have h1 : Filter.Tendsto (fun n : ℕ => H (n / d) - Real.log ((n / d : ℕ) : ℝ))
      Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    simp_rw [C_H_eq_harmonic]
    exact Real.tendsto_harmonic_sub_log.comp (C_tendsto_div_atTop d hd)
  have h2 : Filter.Tendsto (fun n : ℕ => H n - Real.log (n : ℝ))
      Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    simp_rw [C_H_eq_harmonic]
    exact Real.tendsto_harmonic_sub_log
  have h3_log : Filter.Tendsto (fun n : ℕ => Real.log (((n / d : ℕ) : ℝ) / (n : ℝ)))
      Filter.atTop (nhds (-Real.log (d : ℝ))) := by
    have hcont : ContinuousAt Real.log ((d : ℝ)⁻¹) :=
      Real.continuousAt_log (inv_ne_zero (by positivity))
    rw [← Real.log_inv]
    exact hcont.tendsto.comp (C_tendsto_div_cast d hd)
  have h3 : Filter.Tendsto (fun n : ℕ => Real.log ((n / d : ℕ) : ℝ) - Real.log (n : ℝ))
      Filter.atTop (nhds (-Real.log (d : ℝ))) := by
    refine h3_log.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop d] with n hn
    have hnd_pos : 0 < n / d := Nat.div_pos hn hd
    have hn_pos : 0 < n := lt_of_lt_of_le hd hn
    rw [Real.log_div (by positivity) (by positivity)]
  have hsum := (h1.sub h2).add h3
  rw [sub_self, zero_add] at hsum
  refine hsum.congr (fun n => ?_)
  ring


theorem a138Final :
    Filter.Tendsto (fun n : ℕ => F n - H n) Filter.atTop (nhds B3MinusGamma) := by
  have h_tendsto : Filter.Tendsto (fun n : ℕ => ∑' d : ℕ, g d * (H (n / d) - H n))
      Filter.atTop (nhds (∑' d : ℕ, -(g d * Real.log d))) := by
    refine tendsto_tsum_of_dominated_convergence g_summable ?_
      (Filter.Eventually.of_forall C_norm_bound)
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp [C_g_zero]
    · have hmul := (C_tendsto_H_div_sub_H d hd_pos).const_mul (g d)
      simpa [mul_neg] using hmul
  have h_eq : (fun n : ℕ => F n - H n) = (fun n : ℕ => ∑' d : ℕ, g d * (H (n / d) - H n)) :=
    funext C_F_sub_H_eq_tsum
  have h_tsum : ∑' d : ℕ, -(g d * Real.log d) = B3MinusGamma := by
    simpa using g_log_hasSum.neg.tsum_eq
  rw [h_eq, ← h_tsum]
  exact h_tendsto




section B3Identity

open Filter Topology Finset

lemma abel_id (a x : ℕ → ℝ) (c : ℝ) (hx0 : x 0 = 1) (M : ℕ) :
    ∑ n ∈ range M, a n * x n - c =
      (∑ n ∈ range M, a n - c) * x M +
        ∑ n ∈ range M, (∑ i ∈ range (n + 1), a i - c) * (x n - x (n + 1)) := by
  induction M with
  | zero => simp [hx0]
  | succ M ih =>
    have hS : ∑ i ∈ range (M + 1), a i = ∑ i ∈ range M, a i + a M := sum_range_succ a M
    rw [sum_range_succ (fun n => a n * x n),
      sum_range_succ (fun n => (∑ i ∈ range (n + 1), a i - c) * (x n - x (n + 1)))]
    linear_combination ih - x M * hS

theorem abelian (a : ℕ → ℝ) (c : ℝ)
    (hS : Tendsto (fun M => ∑ n ∈ range M, a n) atTop (𝓝 c))
    (hsum : ∀ ε : ℝ, 0 < ε → Summable (fun n : ℕ => a n * ((n : ℝ) + 1) ^ (-ε))) :
    Tendsto (fun ε : ℝ => ∑' n : ℕ, a n * ((n : ℝ) + 1) ^ (-ε)) (𝓝[>] 0) (𝓝 c) := by
  set x : ℝ → ℕ → ℝ := fun ε n => ((n : ℝ) + 1) ^ (-ε) with hx_def
  have hx0 : ∀ ε, x ε 0 = 1 := by intro ε; simp [hx_def]
  have hxnn : ∀ ε n, 0 ≤ x ε n := fun ε n => Real.rpow_nonneg (by positivity) _
  have hxle1 : ∀ ε, 0 < ε → ∀ n, x ε n ≤ 1 := fun ε hε n =>
    Real.rpow_le_one_of_one_le_of_nonpos (by have := n.cast_nonneg (α := ℝ); linarith)
      (by linarith)
  have hxanti : ∀ ε, 0 < ε → ∀ n, x ε (n + 1) ≤ x ε n := fun ε hε n => by
    simp only [hx_def]; push_cast
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hS' : Tendsto (fun M => |∑ n ∈ range M, a n - c|) atTop (𝓝 0) := by
    simpa using (hS.sub_const c).abs
  obtain ⟨K, hK⟩ := hS'.bddAbove_range
  have hK' : ∀ n, |∑ i ∈ range n, a i - c| ≤ K := fun n => hK ⟨n, rfl⟩
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hS) (η / 2) (by linarith)
  have hg : Tendsto (fun ε : ℝ => K * (1 - x ε N0)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => ((N0 : ℝ) + 1) ^ (-ε)) (𝓝 0) (𝓝 1) := by
      have := ((Real.continuousAt_const_rpow (a := (N0 : ℝ) + 1) (b := -0)
        (by positivity)).tendsto).comp (continuous_neg.tendsto (0 : ℝ))
      simpa [Function.comp_def] using this
    have := (h1.const_sub 1).const_mul K
    simpa using this.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hg.eventually (Iio_mem_nhds (half_pos hη))]
    with ε hε hgε
  have hε' : (0 : ℝ) < ε := hε
  have hgε' : K * (1 - x ε N0) < η / 2 := hgε
  rw [Real.dist_eq]
  have hlim : Tendsto (fun M => |∑ n ∈ range M, a n * x ε n - c|) atTop
      (𝓝 |∑' n, a n * x ε n - c|) :=
    (((hsum ε hε').hasSum.tendsto_sum_nat).sub_const c).abs
  have hbound : ∀ M, N0 ≤ M → |∑ n ∈ range M, a n * x ε n - c| ≤ K * (1 - x ε N0) + η / 2 := by
    intro M hM
    rw [abel_id a (x ε) c (hx0 ε) M]
    have hw : ∀ n, 0 ≤ x ε n - x ε (n + 1) := fun n => sub_nonneg.mpr (hxanti ε hε' n)
    have h1 : |(∑ n ∈ range M, a n - c) * x ε M| ≤ η / 2 * x ε M := by
      rw [abs_mul, abs_of_nonneg (hxnn ε M)]
      have := hN0 M hM
      rw [Real.dist_eq] at this
      exact mul_le_mul_of_nonneg_right this.le (hxnn ε M)
    have h2 : |∑ n ∈ range M, (∑ i ∈ range (n + 1), a i - c) * (x ε n - x ε (n + 1))| ≤
        ∑ n ∈ range M, |∑ i ∈ range (n + 1), a i - c| * (x ε n - x ε (n + 1)) := by
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine sum_congr rfl fun n _ => ?_
      rw [abs_mul, abs_of_nonneg (hw n)]
    have h2' := (sum_range_add_sum_Ico
      (fun n => |∑ i ∈ range (n + 1), a i - c| * (x ε n - x ε (n + 1))) hM).symm
    have h3 : ∑ n ∈ range N0, |∑ i ∈ range (n + 1), a i - c| * (x ε n - x ε (n + 1)) ≤
        K * (1 - x ε N0) := by
      calc _ ≤ ∑ n ∈ range N0, K * (x ε n - x ε (n + 1)) :=
            sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hK' _) (hw n)
        _ = K * (1 - x ε N0) := by rw [← mul_sum, sum_range_sub', hx0]
    have h4 : ∑ n ∈ Ico N0 M, |∑ i ∈ range (n + 1), a i - c| * (x ε n - x ε (n + 1)) ≤
        η / 2 * (x ε N0 - x ε M) := by
      calc _ ≤ ∑ n ∈ Ico N0 M, η / 2 * (x ε n - x ε (n + 1)) := by
            refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (hw n)
            have := hN0 (n + 1) (by have := (mem_Ico.mp hn).1; omega)
            rw [Real.dist_eq] at this
            exact this.le
        _ = η / 2 * (x ε N0 - x ε M) := by
            rw [← mul_sum, sum_Ico_eq_sub _ hM, sum_range_sub', sum_range_sub']; ring
    have h5 : η / 2 * x ε N0 ≤ η / 2 := by
      have := mul_le_mul_of_nonneg_left (hxle1 ε hε' N0) (half_pos hη).le
      linarith
    have h6 := abs_add_le ((∑ n ∈ range M, a n - c) * x ε M)
      (∑ n ∈ range M, (∑ i ∈ range (n + 1), a i - c) * (x ε n - x ε (n + 1)))
    linarith
  have := le_of_tendsto hlim (eventually_atTop.mpr ⟨N0, hbound⟩)
  linarith

open ArithmeticFunction in
lemma zeta_side : Tendsto (fun s : ℝ => LSeries (fun n => (vonMangoldt n : ℂ)) s - riemannZeta s)
    (𝓝[>] 1) (𝓝 (-2 * (Real.eulerMascheroniConstant : ℂ))) := by
  have h1 := (Asymptotics.isLittleO_one_iff ℂ).mp
    log_deriv_riemannZeta_add_inv_sub_sub_isLittleO
  have h2 := tendsto_riemannZeta_sub_one_div
  have hC := (h1.neg.sub h2).sub_const (Real.eulerMascheroniConstant : ℂ)
  have hR : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact Set.mem_compl_singleton_iff.mpr (by exact_mod_cast (ne_of_gt ha))
  have hlim : (-0 - (Real.eulerMascheroniConstant : ℂ) - Real.eulerMascheroniConstant) =
      -2 * (Real.eulerMascheroniConstant : ℂ) := by ring
  rw [← hlim]
  refine (hC.comp hR).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1 < ((s : ℂ)).re := by simpa using hs
  simp only [Function.comp, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs']
  ring




open ArithmeticFunction in
noncomputable def bseq (n : ℕ) : ℝ := (vonMangoldt (n + 1) - 1) / ((n : ℝ) + 1)

open ArithmeticFunction in
lemma bseq_hasSum (s : ℝ) (hs : 1 < s) :
    HasSum (fun n : ℕ => bseq n * ((n : ℝ) + 1) ^ (-(s - 1)))
      (LSeries (fun n => (vonMangoldt n : ℂ)) s - riemannZeta s).re := by
  have hs' : 1 < ((s : ℂ)).re := by simpa using hs
  have hL := (LSeriesSummable_vonMangoldt hs').LSeriesHasSum
  have hZ := (LSeriesSummable_one_iff.mpr hs').LSeriesHasSum
  rw [LSeries_one_eq_riemannZeta hs'] at hZ
  have hD0 : HasSum (fun n => LSeries.term (fun n => (vonMangoldt n : ℂ)) s n -
      LSeries.term 1 s n) (LSeries (fun n => (vonMangoldt n : ℂ)) s - riemannZeta s) :=
    HasSum.sub hL hZ
  have hD := (hasSum_nat_add_iff' 1).mpr hD0
  simp only [range_one, sum_singleton, LSeries.term_zero, sub_zero] at hD
  have key : ∀ n : ℕ, LSeries.term (fun n => (vonMangoldt n : ℂ)) s (n + 1) -
      LSeries.term 1 s (n + 1) = ((bseq n * ((n : ℝ) + 1) ^ (-(s - 1)) : ℝ) : ℂ) := by
    intro n
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), LSeries.term_of_ne_zero (Nat.succ_ne_zero n),
      Complex.ofReal_mul, Complex.ofReal_cpow (by positivity)]
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [bseq, Pi.one_apply]
    push_cast
    rw [Complex.cpow_neg, Complex.cpow_sub _ _ hn, Complex.cpow_one]
    have : ((n : ℂ) + 1) ^ (s : ℂ) ≠ 0 := by
      rw [Complex.cpow_ne_zero_iff_of_exponent_ne_zero]; exact hn
      exact_mod_cast (show s ≠ 0 by linarith)
    field_simp
  simp only [key] at hD
  simpa using Complex.hasSum_re hD

lemma prime_pow_hasSum
    (hSumm : Summable (fun p : Nat.Primes => Real.log ((p : ℕ) : ℝ) /
      (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))) :
    HasSum (fun k : ℕ => (ArithmeticFunction.vonMangoldt k -
        (if k.Prime then Real.log k else 0)) / (k : ℝ))
      (∑' p : Nat.Primes, Real.log ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))) := by
  set u : ℕ → ℝ := fun k => (ArithmeticFunction.vonMangoldt k -
        (if k.Prime then Real.log k else 0)) / (k : ℝ) with hu
  let φ : Nat.Primes × ℕ → ℕ := fun q => (q.1 : ℕ) ^ (q.2 + 2)
  have hinj : Function.Injective φ := by
    rintro ⟨p, j⟩ ⟨q, i⟩ h
    have := Nat.Prime.pow_inj p.2 q.2 (show (p : ℕ) ^ ((j + 1) + 1) = (q : ℕ) ^ ((i + 1) + 1) from h)
    exact Prod.ext (Subtype.ext this.1) (by simp only; omega)
  have hnp : ∀ (p : ℕ) (m : ℕ), m ≠ 1 → ¬ (p ^ m).Prime := by
    intro p m hm h
    exact hm (prime_pow_iff.mp (Nat.prime_iff.mp h)).2
  have hsupp : ∀ k ∉ Set.range φ, u k = 0 := by
    intro k hk
    simp only [hu]
    by_cases hkp : k.Prime
    · rw [if_pos hkp, ArithmeticFunction.vonMangoldt_apply_prime hkp]; simp
    · rw [if_neg hkp]
      by_cases hΛ : ArithmeticFunction.vonMangoldt k = 0
      · simp [hΛ]
      · exfalso
        rw [ArithmeticFunction.vonMangoldt_eq_zero_iff, not_not, isPrimePow_nat_iff] at hΛ
        obtain ⟨p, m, hp, hm, rfl⟩ := hΛ
        have hm1 : m ≠ 1 := by rintro rfl; exact hkp (by simpa using hp)
        exact hk ⟨(⟨p, hp⟩, m - 2), by simp only [φ]; congr 1; omega⟩
  have hcomp : ∀ q : Nat.Primes × ℕ, u (φ q) = Real.log ((q.1 : ℕ) : ℝ) / ((q.1 : ℕ) : ℝ) ^ 2 *
      (1 / ((q.1 : ℕ) : ℝ)) ^ q.2 := by
    rintro ⟨p, j⟩
    simp only [hu, φ]
    rw [if_neg (hnp _ _ (by omega)), ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime p.2]
    have hp0 : ((p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast p.2.ne_zero
    push_cast
    rw [one_div, inv_pow, pow_add, sub_zero]
    field_simp
  have hfib : ∀ p : Nat.Primes, HasSum (fun j : ℕ => u (φ (p, j)))
      (Real.log ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))) := by
    intro p
    have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_lt
    have h0 : (0 : ℝ) ≤ 1 / ((p : ℕ) : ℝ) := by positivity
    have h1 : 1 / ((p : ℕ) : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hp1
    have := (hasSum_geometric_of_lt_one h0 h1).mul_left
      (Real.log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2)
    have e : (fun j : ℕ => u (φ (p, j))) = fun i => Real.log ((p : ℕ) : ℝ) /
        ((p : ℕ) : ℝ) ^ 2 * (1 / ((p : ℕ) : ℝ)) ^ i := funext fun j => hcomp (p, j)
    have hp0 : ((p : ℕ) : ℝ) ≠ 0 := by positivity
    have hp1' : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
    have hv : Real.log ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) =
        Real.log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 * (1 - 1 / ((p : ℕ) : ℝ))⁻¹ := by
      rw [one_sub_div hp0, inv_div]
      field_simp
    rw [e, hv]
    exact this
  have hnn : 0 ≤ (u ∘ φ) := by
    intro q
    simp only [Function.comp, hcomp]
    have : (0 : ℝ) ≤ Real.log ((q.1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.1.2.one_lt.le)
    positivity
  have hsum : Summable (u ∘ φ) := by
    rw [summable_prod_of_nonneg hnn]
    refine ⟨fun p => (hfib p).summable, ?_⟩
    simpa [Function.comp, (hfib _).tsum_eq] using hSumm
  have : HasSum (u ∘ φ) (∑' p : Nat.Primes, Real.log ((p : ℕ) : ℝ) /
      (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))) := by
    convert hsum.hasSum using 1
    rw [hsum.tsum_prod]
    exact tsum_congr fun p => ((hfib p).tsum_eq).symm
  exact (hinj.hasSum_iff hsupp).mp this


lemma prime_log_summable : Summable (fun p : Nat.Primes => Real.log ((p : ℕ) : ℝ) /
    (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))) := by
  have h := (B3_term_summable.prod_symm).prod
  have e : (fun p : Nat.Primes => ∑' d : ℕ, (Function.uncurry B3_term) (p, d).swap) =
      fun p : Nat.Primes => -(Real.log ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))) := by
    funext p
    exact B3_tsum_term_prime p
  rw [e] at h
  simpa using h.neg

lemma sum_range_shift (f : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ range M, f (n + 1) = ∑ k ∈ Icc 1 M, f k := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih, sum_Icc_succ_top (by omega)]

theorem B3_eq (B3 : ℝ) (hB3 : Tendsto OMA.S_oeis_a138321.mertens3 atTop (𝓝 B3)) :
    B3 = B3MinusGamma + Real.eulerMascheroniConstant := by
  set u : ℕ → ℝ := fun k => (ArithmeticFunction.vonMangoldt k -
    (if k.Prime then Real.log k else 0)) / (k : ℝ) with hu_def
  have hu : Tendsto (fun M : ℕ => ∑ k ∈ range (M + 1), u k) atTop (𝓝 B3MinusGamma) :=
    (prime_pow_hasSum prime_log_summable).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hHl : Tendsto (fun n : ℕ => H n - Real.log n) atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa [C_H_eq_harmonic] using Real.tendsto_harmonic_sub_log
  have hc : Tendsto (fun M => ∑ n ∈ range M, bseq n) atTop
      (𝓝 (B3MinusGamma - B3 - Real.eulerMascheroniConstant)) := by
    refine ((hu.sub hB3).sub hHl).congr fun M => ?_
    have h1 : ∑ n ∈ range M, bseq n = ∑ k ∈ Icc 1 M,
        (ArithmeticFunction.vonMangoldt k - 1) / (k : ℝ) := by
      rw [← sum_range_shift]
      refine sum_congr rfl fun n _ => ?_
      simp [bseq]
    have h2 : ∑ k ∈ range (M + 1), u k = ∑ k ∈ Icc 1 M, u k := by
      rw [sum_range_succ', ← sum_range_shift]
      simp [hu_def]
    have h3 : ∑ p ∈ (Icc 1 M).filter Nat.Prime, Real.log p / p =
        ∑ k ∈ Icc 1 M, (if k.Prime then Real.log k else 0) / (k : ℝ) := by
      rw [sum_filter]
      refine sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    have h4 : H M = ∑ k ∈ Icc 1 M, 1 / (k : ℝ) := rfl
    have h5 : ∑ k ∈ Icc 1 M, (ArithmeticFunction.vonMangoldt k - 1) / (k : ℝ) =
        ∑ k ∈ Icc 1 M, u k + ∑ k ∈ Icc 1 M, (if k.Prime then Real.log k else 0) / (k : ℝ) -
          ∑ k ∈ Icc 1 M, 1 / (k : ℝ) := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      simp only [hu_def]
      ring
    simp only [OMA.S_oeis_a138321.mertens3]
    rw [h1, h2, h5, ← h3, h4]
    ring
  have hA := abelian bseq _ hc (fun ε hε => by
    have := (bseq_hasSum (1 + ε) (by linarith)).summable
    simpa using this)
  have hZ := (Complex.continuous_re.tendsto _).comp zeta_side
  have hshift : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_sub_right (1 : ℝ)).tendsto 1
      rw [sub_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Ioi.mp hs))
  have hA' := hA.comp hshift
  have hZ' := hZ.congr' (f₂ := (fun ε : ℝ => ∑' n : ℕ, bseq n * ((n : ℝ) + 1) ^ (-ε)) ∘
      (fun s : ℝ => s - 1)) (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((bseq_hasSum s hs).tsum_eq).symm)
  have huniq := tendsto_nhds_unique hA' hZ'
  simp at huniq
  linarith

end B3Identity

theorem main_proof : type_of% @OMA.S_oeis_a138321.main := by
  intro B3 hB3
  have hF : ∀ n : ℕ, OMA.S_oeis_a138321.F n - OMA.S_oeis_a138321.H n = F n - H n := by
    intro n
    simp only [OMA.S_oeis_a138321.F, F, OMA.S_oeis_a138321.H, H, Finset.sum_filter]
  rw [B3_eq B3 hB3, add_sub_cancel_right]
  simpa only [hF] using a138Final

end OMA.Solution_oeis_a138321

theorem OMA.solution : type_of% @OMA.S_oeis_a138321.main := OMA.Solution_oeis_a138321.main_proof
