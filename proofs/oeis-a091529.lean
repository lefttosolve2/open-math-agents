import OMAStatements.S_oeis_a091529

open Filter Finset Topology
open OMA.S_oeis_a091529

namespace OMA.X_oeis_a091529

lemma dvd_factorial_quotient {q k j : ℕ} (hq : 0 < q) (hk : 2 * q ≤ k)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k) : q ∣ k.factorial / j := by
  have hj : j - 1 ∈ range k := mem_range.mpr (by omega)
  have hprod : (∏ i ∈ (range k).erase (j - 1), (i + 1)) * j = k.factorial := by
    rw [Nat.factorial_eq_prod_range_add_one k,
      ← prod_erase_mul (range k) (fun i => i + 1) hj, Nat.sub_add_cancel hj₁]
  rw [← hprod, Nat.mul_div_cancel _ (by omega : 0 < j)]
  obtain ⟨m, hm₁, hm₂, hmj, hmq⟩ : ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ m ≠ j ∧ q ∣ m := by
    by_cases h : q = j
    · exact ⟨2 * q, by omega, hk, by omega, dvd_mul_left q 2⟩
    · exact ⟨q, by omega, by omega, h, dvd_rfl⟩
  have hm : m - 1 ∈ (range k).erase (j - 1) :=
    mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  have hd := dvd_prod_of_mem (fun i => i + 1) hm
  rw [Nat.sub_add_cancel hm₁] at hd
  exact hmq.trans hd

lemma residue_zero_of_small_factors {n : ℕ}
    (hsmall : ∀ p : ℕ, p.Prime → 0 < (n + 1).factorization p →
      4 * p ^ (n + 1).factorization p ≤ n) : residue n = 0 := by
  unfold residue
  apply Nat.mod_eq_zero_of_dvd
  apply dvd_sum
  intro k hk
  apply dvd_sum
  intro j hj
  have hk' := mem_Icc.mp hk
  have hj' := mem_Icc.mp hj
  let t := (k.factorial / j) * (n - k).factorial
  change n + 1 ∣ t
  by_cases ht : t = 0
  · exact ht ▸ dvd_zero _
  apply (Nat.factorization_le_iff_dvd (by omega) ht).mp
  intro p
  by_cases hp : p.Prime
  · by_cases he : 0 < (n + 1).factorization p
    · let q := p ^ (n + 1).factorization p
      have hq : 0 < q := pow_pos hp.pos _
      have hqn : 4 * q ≤ n := hsmall p hp he
      apply (hp.pow_dvd_iff_le_factorization ht).mp
      change q ∣ t
      by_cases h : 2 * q ≤ k
      · exact dvd_mul_of_dvd_left (dvd_factorial_quotient hq h hj'.1 hj'.2) _
      · exact dvd_mul_of_dvd_right (Nat.dvd_factorial hq (by omega)) _
    · omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma nonzero_residue_cofactor {n : ℕ} (hn : residue n ≠ 0) :
    ∃ c q : ℕ, 1 ≤ c ∧ c ≤ 4 ∧ IsPrimePow q ∧ n + 1 = c * q := by
  have hf : ¬ ∀ p : ℕ, p.Prime → 0 < (n + 1).factorization p →
      4 * p ^ (n + 1).factorization p ≤ n := fun h => hn (residue_zero_of_small_factors h)
  push Not at hf
  obtain ⟨p, hp, he, hbig⟩ := hf
  let q := p ^ (n + 1).factorization p
  have hq : 0 < q := pow_pos hp.pos _
  obtain ⟨c, hc⟩ := (hp.pow_dvd_iff_le_factorization (by omega : n + 1 ≠ 0)).mpr le_rfl
  change n + 1 = q * c at hc
  have hc₀ : 1 ≤ c := by
    by_contra! h
    have hc' : c = 0 := by omega
    simp [hc'] at hc
  have hc₄ : c ≤ 4 := by
    by_contra! h
    have hqc : q * 5 ≤ q * c := Nat.mul_le_mul_left q h
    change n < 4 * q at hbig
    omega
  exact ⟨c, q, hc₀, hc₄, (isPrimePow_nat_iff _).mpr ⟨p, _, hp, he, rfl⟩,
    hc.trans (Nat.mul_comm _ _)⟩

def primePowersUpTo (n : ℕ) : Finset ℕ := (Icc 1 n).filter IsPrimePow

lemma large_count_bound (n K : ℕ) (hK : 0 < K) :
    (((primePowersUpTo n).filter (fun m => ¬ m.minFac < K)).card : ℝ) * Real.log K
      ≤ (Real.log 4 + 4) * n := by
  let s := (primePowersUpTo n).filter (fun m => ¬ m.minFac < K)
  have hsum : Chebyshev.psi n =
      ∑ m ∈ Icc 1 n, ArithmeticFunction.vonMangoldt m := by
    simp [Chebyshev.psi, ← Icc_add_one_left_eq_Ioc]
  calc
    _ = ∑ _ ∈ s, Real.log K := by simp [s, nsmul_eq_mul]
    _ ≤ ∑ m ∈ s, ArithmeticFunction.vonMangoldt m := by
      apply sum_le_sum
      intro m hm
      have h := mem_filter.mp hm
      rw [ArithmeticFunction.vonMangoldt_apply, if_pos (mem_filter.mp h.1).2]
      exact Real.log_le_log (by exact_mod_cast hK)
        (by exact_mod_cast Nat.le_of_not_gt h.2)
    _ ≤ Chebyshev.psi n := by
      rw [hsum]
      exact sum_le_sum_of_subset_of_nonneg
        (fun m hm => (mem_filter.mp (mem_filter.mp hm).1).1)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ _ := Chebyshev.psi_le_const_mul_self (by positivity)

lemma small_count_bound (n K : ℕ) :
    ((primePowersUpTo n).filter (fun m => m.minFac < K)).card ≤
      2 ^ K.primesBelow.card * n.sqrt := by
  apply le_trans (card_le_card ?_) (Nat.smoothNumbersUpTo_card_le n K)
  intro m hm
  obtain ⟨hm', hmK⟩ := mem_filter.mp hm
  obtain ⟨hmn, hmpp⟩ := mem_filter.mp hm'
  refine Nat.mem_smoothNumbersUpTo.mpr ⟨(mem_Icc.mp hmn).2, ?_⟩
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff m).mp hmpp
  rw [hp.pow_minFac he.ne'] at hmK
  rw [Nat.mem_smoothNumbers']
  intro r hr hrdvd
  rwa [hr.dvd_of_dvd_pow hrdvd |> (Nat.prime_dvd_prime_iff_eq hr hp).mp]

lemma prime_powers_sparse {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((primePowersUpTo n).card : ℝ) ≤ ε * n := by
  let A := Real.log 4 + 4
  have hA : 0 < A := by
    dsimp [A]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp (A / (ε / 2)))
  have hlog : A / (ε / 2) ≤ Real.log (K : ℝ) := by
    rw [← Real.log_exp (A / (ε / 2))]
    exact Real.log_le_log (Real.exp_pos _) hK.le
  have hKpos : 0 < K := by
    exact_mod_cast (Real.exp_pos _).trans hK
  have hlogpos : 0 < Real.log (K : ℝ) := (div_pos hA (by positivity)).trans_le hlog
  have hlog' : A ≤ ε / 2 * Real.log (K : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ (by positivity : 0 < ε / 2)).mp hlog
  let C : ℝ := (2 : ℝ) ^ K.primesBelow.card
  obtain ⟨J, hJ⟩ := exists_nat_gt (C / (ε / 2))
  filter_upwards [eventually_ge_atTop (J ^ 2)] with n hn
  have hJ' : (J : ℝ) ≤ n.sqrt := by exact_mod_cast Nat.le_sqrt'.mpr hn
  have hC : C ≤ ε / 2 * (n.sqrt : ℝ) := by
    exact (le_trans ((div_le_iff₀ (by positivity : 0 < ε / 2)).mp hJ.le)
      (mul_le_mul_of_nonneg_right hJ' (by positivity))).trans_eq (mul_comm _ _)
  have hsq : (n.sqrt : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hsmall : (((primePowersUpTo n).filter (fun m => m.minFac < K)).card : ℝ)
      ≤ ε / 2 * n := by
    calc
      _ ≤ C * n.sqrt := by
        dsimp [C]
        exact_mod_cast small_count_bound n K
      _ ≤ ε / 2 * (n.sqrt : ℝ) ^ 2 := by
        simpa [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (n.sqrt : ℝ))
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hbig : (((primePowersUpTo n).filter (fun m => ¬ m.minFac < K)).card : ℝ)
      ≤ ε / 2 * n := by
    refine ((le_div_iff₀ hlogpos).mpr (large_count_bound n K hKpos)).trans ?_
    apply (div_le_iff₀ hlogpos).mpr
    have h' := mul_le_mul_of_nonneg_right hlog' (by positivity : 0 ≤ (n : ℝ))
    simpa [A, mul_assoc, mul_left_comm, mul_comm] using h'
  rw [← card_filter_add_card_filter_not (s := primePowersUpTo n) (fun m => m.minFac < K),
    Nat.cast_add]
  linarith

lemma residue_count_bound (N : ℕ) :
    ((Icc 1 N).filter (fun n => residue n ≠ 0)).card ≤
      4 * (primePowersUpTo (N + 1)).card := by
  let s := (Icc 1 4).product (primePowersUpTo (N + 1))
  let F : ℕ × ℕ → ℕ := fun p => p.1 * p.2 - 1
  have hsub : (Icc 1 N).filter (fun n => residue n ≠ 0) ⊆ s.image F := by
    intro n hn
    have h := mem_filter.mp hn
    obtain ⟨c, q, hc, hc', hq, he⟩ := nonzero_residue_cofactor h.2
    have hqle : q ≤ n + 1 := by rw [he]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hqpos : 1 ≤ q := hq.pos
    refine mem_image.mpr ⟨(c, q), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hc, hc'⟩, mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hqpos, hqle.trans (Nat.succ_le_succ (mem_Icc.mp h.1).2)⟩, hq⟩⟩, ?_⟩
    dsimp [F]
    rw [← he]
    omega
  calc
    _ ≤ (s.image F).card := card_le_card hsub
    _ ≤ s.card := card_image_le
    _ = _ := by norm_num [s, Nat.card_Icc]

end OMA.X_oeis_a091529

open OMA.X_oeis_a091529

theorem OMA.solution : type_of% @OMA.S_oeis_a091529.main := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (by positivity),
    fun ε hε => ?_⟩
  have h := (tendsto_add_atTop_nat 1).eventually (prime_powers_sparse (show 0 < ε / 16 by positivity))
  filter_upwards [h, eventually_ge_atTop 1] with N hN h₁
  apply (div_lt_iff₀ (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h₁ : 0 < (N : ℝ))).mpr
  have hbound : (((Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ)
      ≤ 4 * ((primePowersUpTo (N + 1)).card : ℝ) := by exact_mod_cast residue_count_bound N
  simp only [Nat.cast_add, Nat.cast_one] at hN
  have h₁' : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  have hpos : 0 < ε * (N : ℝ) := mul_pos hε (by linarith)
  nlinarith
