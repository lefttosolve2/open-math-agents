import OMAStatements.S_arxiv_2108_03188

open OMA.S_arxiv_2108_03188 PowerSeries Finset Finset.HasAntidiagonal

private lemma coeff_pow_eq_zero_of_lt {R : Type} [CommRing R] {b : PowerSeries R}
    (hb : constantCoeff b = 0) :
    ∀ (d e : ℕ), e < d → coeff e (b ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro e h; omega
  | succ d ih =>
    intro e h
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hsum : ij.1 + ij.2 = e := mem_antidiagonal.1 hij
    by_cases hj : ij.2 = 0
    · rw [hj, coeff_zero_eq_constantCoeff, hb, mul_zero]
    · have hi : ij.1 < d := by omega
      rw [ih ij.1 hi, zero_mul]

private lemma coeff_subst_exp_eq_sum {R : Type} [CommRing R] [Algebra ℚ R]
    {b : PowerSeries R} (hb : constantCoeff b = 0) {e m : ℕ} (hem : e ≤ m) :
    coeff e ((exp R).subst b) =
      ∑ d ∈ Finset.range (m + 1),
        algebraMap ℚ R (1 / (d.factorial : ℚ)) * coeff e (b ^ d) := by
  rw [PowerSeries.coeff_subst' (HasSubst.of_constantCoeff_zero' hb)]
  have hsub : Function.support (fun d : ℕ => coeff d (exp R) • coeff e (b ^ d)) ⊆
      (Finset.range (m + 1) : Set ℕ) := by
    intro d hd
    simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    push_neg at hge
    have hlt : e < d := by omega
    rw [coeff_pow_eq_zero_of_lt hb d e hlt, mul_zero] at hd
    exact hd rfl
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_exp, smul_eq_mul]

private lemma choose_div_factorial {R : Type} [CommRing R] [Algebra ℚ R]
    {d k : ℕ} (hk : k ≤ d) :
    algebraMap ℚ R (1 / (d.factorial : ℚ)) * (d.choose k : R) =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) * algebraMap ℚ R (1 / ((d - k).factorial : ℚ)) := by
  rw [← map_natCast (algebraMap ℚ R) (d.choose k), ← map_mul, ← map_mul]
  congr 1
  have hfac : (d.choose k : ℚ) * (k.factorial : ℚ) * ((d - k).factorial : ℚ) = (d.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hd : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  have hk0 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hdk0 : ((d - k).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (d - k)
  field_simp [hd, hk0, hdk0]
  linarith

private lemma coeff_subst_exp_add {R : Type} [CommRing R] [Algebra ℚ R]
    {f g : PowerSeries R} (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (n : ℕ) :
    coeff n ((exp R).subst (f + g)) =
      ∑ ij ∈ antidiagonal n,
        coeff ij.1 ((exp R).subst f) * coeff ij.2 ((exp R).subst g) := by
  have hfg : constantCoeff (f + g) = 0 := by rw [map_add, hf, hg, add_zero]
  rw [coeff_subst_exp_eq_sum hfg le_rfl]
  have hstep1 :
      ∑ d ∈ Finset.range (n + 1),
        algebraMap ℚ R (1 / (d.factorial : ℚ)) * coeff n ((f + g) ^ d) =
      ∑ d ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (d + 1),
          algebraMap ℚ R (1 / (k.factorial : ℚ)) *
            algebraMap ℚ R (1 / ((d - k).factorial : ℚ)) *
            coeff n (f ^ k * g ^ (d - k)) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [add_pow, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hmul : coeff n (f ^ k * g ^ (d - k) * (d.choose k : PowerSeries R)) =
        (d.choose k : R) * coeff n (f ^ k * g ^ (d - k)) := by
      rw [mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    rw [hmul, ← mul_assoc, choose_div_factorial hkd]
  rw [hstep1]
  have hstep2 :
      ∑ d ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (d + 1),
          algebraMap ℚ R (1 / (k.factorial : ℚ)) *
            algebraMap ℚ R (1 / ((d - k).factorial : ℚ)) *
            coeff n (f ^ k * g ^ (d - k)) =
      ∑ ij ∈ antidiagonal n,
        ∑ d ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (d + 1),
            (algebraMap ℚ R (1 / (k.factorial : ℚ)) * coeff ij.1 (f ^ k)) *
            (algebraMap ℚ R (1 / ((d - k).factorial : ℚ)) * coeff ij.2 (g ^ (d - k))) := by
    trans (∑ d ∈ Finset.range (n + 1), ∑ ij ∈ antidiagonal n, ∑ k ∈ Finset.range (d + 1),
      (algebraMap ℚ R (1 / (k.factorial : ℚ)) * coeff ij.1 (f ^ k)) *
      (algebraMap ℚ R (1 / ((d - k).factorial : ℚ)) * coeff ij.2 (g ^ (d - k))))
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij _ => by ring
    · rw [Finset.sum_comm]
  rw [hstep2]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hsum : ij.1 + ij.2 = n := mem_antidiagonal.1 hij
  have hi_le : ij.1 ≤ n := by omega
  have hj_le : ij.2 ≤ n := by omega
  rw [coeff_subst_exp_eq_sum hf hi_le, coeff_subst_exp_eq_sum hg hj_le, Finset.sum_mul_sum]
  set u : ℕ → R := fun k => algebraMap ℚ R (1 / (k.factorial : ℚ)) * coeff ij.1 (f ^ k)
  set v : ℕ → R := fun l => algebraMap ℚ R (1 / (l.factorial : ℚ)) * coeff ij.2 (g ^ l)
  have hprod_eq :
      ∑ kl ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), u kl.1 * v kl.2 =
      ∑ kl ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun kl => kl.1 + kl.2 ≤ n),
        u kl.1 * v kl.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun kl hkl hnot => ?_
    simp only [Finset.mem_filter, not_and, not_le] at hnot
    have hgt : n < kl.1 + kl.2 := hnot hkl
    by_cases hk : ij.1 < kl.1
    · have hu0 : u kl.1 = 0 := by
        dsimp only [u]
        rw [coeff_pow_eq_zero_of_lt hf kl.1 ij.1 hk, mul_zero]
      rw [hu0, zero_mul]
    · have hl : ij.2 < kl.2 := by omega
      have hv0 : v kl.2 = 0 := by
        dsimp only [v]
        rw [coeff_pow_eq_zero_of_lt hg kl.2 ij.2 hl, mul_zero]
      rw [hv0, mul_zero]
  rw [← Finset.sum_product', hprod_eq]
  rw [show (∑ d ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (d + 1), u k * v (d - k)) =
      ∑ dk ∈ (Finset.range (n + 1)).sigma (fun d => Finset.range (d + 1)), u dk.2 * v (dk.1 - dk.2) by
    rw [Finset.sum_sigma]]
  refine Finset.sum_nbij'
    (fun (dk : Σ _ : ℕ, ℕ) => (dk.2, dk.1 - dk.2))
    (fun (kl : ℕ × ℕ) => ⟨kl.1 + kl.2, kl.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro dk hdk
    simp only [Finset.mem_sigma, Finset.mem_range] at hdk
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro kl hkl
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkl
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · intro dk hdk
    simp only [Finset.mem_sigma, Finset.mem_range] at hdk
    ext
    · dsimp; omega
    · rfl
  · intro kl hkl
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkl
    ext <;> dsimp <;> omega
  · intro dk _
    rfl

private lemma powerSumLog_add {R : Type} [CommRing R] [Algebra ℚ R]
    (p q : ℕ → R) (e : Bool) :
    powerSumLog (p + q) e = powerSumLog p e + powerSumLog q e := by
  ext m
  cases m with
  | zero => simp [powerSumLog]
  | succ k =>
    simp only [powerSumLog, map_add, coeff_mk, Pi.add_apply]
    ring

private lemma constantCoeff_powerSumLog {R : Type} [CommRing R] [Algebra ℚ R]
    (p : ℕ → R) (e : Bool) :
    constantCoeff (powerSumLog p e) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [powerSumLog]

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03188.main := by
  intro R _ _ p q n
  refine ⟨?_, ?_⟩
  · simp only [symmetricSeries, powerSumLog_add]
    exact coeff_subst_exp_add (constantCoeff_powerSumLog p true) (constantCoeff_powerSumLog q true) n
  · simp only [symmetricSeries, powerSumLog_add]
    exact coeff_subst_exp_add (constantCoeff_powerSumLog p false) (constantCoeff_powerSumLog q false) n
