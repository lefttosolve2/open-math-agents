import OMAStatements.S_arxiv_2512_18121

open Complex OMA.S_arxiv_2512_18121

private theorem coeff_eq (a : ℂ) (q : ℕ) (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) (n : ℕ) :
    aperyCoefficient a q n = Gamma a ^ q * regularizedHGFunCoeff
      ((1 / 2 : ℂ) ::ₘ Multiset.replicate q a) (Multiset.replicate q (a + 1)) n := by
  have hz (m : ℕ) : a + (m : ℂ) ≠ 0 := by
    intro hh
    exact ha m (eq_neg_of_add_eq_zero_left hh)
  induction n with
  | zero =>
    have h0 : a ≠ 0 := by simpa using ha 0
    have hΓ := Gamma_ne_zero ha
    simp [aperyCoefficient, regularizedHGFunCoeff, Multiset.map_replicate,
      Gamma_add_one _ h0, mul_pow, hΓ]
  | succ n ih =>
    have hb : ∀ k ∈ Multiset.replicate q (a + 1), k ≠ -(n : ℂ) := by
      intro k hk hk0
      have h := Multiset.eq_of_mem_replicate hk
      apply hz (n + 1)
      rw [h] at hk0
      push_cast
      linear_combination hk0
    rw [regularizedHGFunCoeff_add_one hb, ← mul_assoc, ← ih]
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_replicate,
      Multiset.prod_replicate, aperyCoefficient, Nat.cast_succ, pow_succ (4 : ℂ)]
    have hc := congrArg (fun m : ℕ => (m : ℂ)) (Nat.succ_mul_centralBinom_succ n)
    push_cast at hc
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hre : (n : ℂ) + a ≠ 0 := by simpa [add_comm] using hz n
    have hs : (n : ℂ) + 1 + a ≠ 0 := by simpa [add_comm, add_left_comm, add_assoc] using hz (n + 1)
    have he : (a + 1 + (n : ℂ)) ^ q = ((n : ℂ) + 1 + a) ^ q := by ring
    rw [he]
    rw [show a + (n : ℂ) = (n : ℂ) + a by ring]
    field_simp
    linear_combination 2 * hc

private noncomputable def normalizedBinomial (n : ℕ) : ℝ :=
  (n.centralBinom : ℝ) / 4 ^ n

private theorem summable_bound : Summable (fun n => normalizedBinomial n / ((n : ℝ) + 1)) := by
  have htel (n : ℕ) : normalizedBinomial n / ((n : ℝ) + 1) =
      2 * (normalizedBinomial n - normalizedBinomial (n + 1)) := by
    have hc := congrArg (fun m : ℕ => (m : ℝ)) (Nat.succ_mul_centralBinom_succ n)
    push_cast at hc
    simp only [normalizedBinomial, pow_succ (4 : ℝ)]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    linear_combination 2 * hc
  have hb (n : ℕ) : 0 ≤ normalizedBinomial n := by
    unfold normalizedBinomial
    positivity
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n,
      normalizedBinomial i / ((i : ℝ) + 1)) = 2 * (1 - normalizedBinomial n) := by
    induction n with
    | zero => simp [normalizedBinomial]
    | succ n ih => rw [Finset.sum_range_succ, ih, htel]; ring
  refine summable_of_sum_range_le (c := 2) (fun n => div_nonneg (hb n) (by positivity)) ?_
  intro n
  rw [hsum]
  linarith [hb n]

private theorem summable_apery (a x : ℂ) (q : ℕ) (hq : 0 < q) (hx : ‖x‖ ≤ 1) :
    Summable (fun n => aperyCoefficient a q n * x ^ n) := by
  apply (summable_bound.mul_left 2).of_norm_bounded_eventually_nat
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * ‖a‖ + 2)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : 2 * ‖a‖ + 2 ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  have htri : (n : ℝ) ≤ ‖(n : ℂ) + a‖ + ‖a‖ := by
    simpa using norm_sub_le ((n : ℂ) + a) a
  have hpow : (n : ℝ) + 1 ≤ 2 * ‖(n : ℂ) + a‖ ^ q := by
    have hbase : 1 ≤ ‖(n : ℂ) + a‖ := by linarith [norm_nonneg a]
    have hp := le_self_pow₀ hbase (Nat.ne_of_gt hq)
    linarith
  have hxpow : ‖x‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  have hpos : 0 < ‖(n : ℂ) + a‖ ^ q := by linarith
  simp only [aperyCoefficient, norm_mul, norm_div, norm_pow, Complex.norm_natCast,
    show ‖(4 : ℂ)‖ = 4 by norm_num, normalizedBinomial]
  calc
    _ ≤ (n.centralBinom : ℝ) / (‖(n : ℂ) + a‖ ^ q * 4 ^ n) :=
      mul_le_of_le_one_right (by positivity) hxpow
    _ ≤ 2 * ((n.centralBinom : ℝ) / 4 ^ n / ((n : ℝ) + 1)) := by
      have hnpos : 0 < (n : ℝ) + 1 := by positivity
      have h4 : 0 < (4 : ℝ) ^ n := by positivity
      have hb : 0 ≤ (n.centralBinom : ℝ) / 4 ^ n := by positivity
      calc
        _ = ((n.centralBinom : ℝ) / 4 ^ n) / ‖(n : ℂ) + a‖ ^ q := by
          field_simp
        _ ≤ (2 * ((n.centralBinom : ℝ) / 4 ^ n)) / ((n : ℝ) + 1) := by
          apply (div_le_div_iff₀ hpos hnpos).2
          calc
            _ ≤ ((n.centralBinom : ℝ) / 4 ^ n) * (2 * ‖(n : ℂ) + a‖ ^ q) :=
              mul_le_mul_of_nonneg_left hpow hb
            _ = _ := by ring
        _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_18121.main := by
  intro a x q ha hq hx
  have he : (∑' n : ℕ, aperyCoefficient a q n * x ^ n) =
      Gamma a ^ q * regularizedHGFun
        ((1 / 2 : ℂ) ::ₘ Multiset.replicate q a) (Multiset.replicate q (a + 1)) x := by
    rw [regularizedHGFun, regularizedHGFunSeries]
    change _ = Gamma a ^ q * FormalMultilinearSeries.ofScalarsSum _ x
    rw [FormalMultilinearSeries.ofScalars_sum_eq, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [coeff_eq a q ha n, smul_eq_mul, mul_assoc]
  rw [← he]
  exact (summable_apery a x q hq hx).hasSum

