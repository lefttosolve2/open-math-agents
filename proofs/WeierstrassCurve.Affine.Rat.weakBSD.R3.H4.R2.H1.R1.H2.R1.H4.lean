import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1

/-!
Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1.R1.H2.R1.H4`:
A multiplicative function `f : ArithmeticFunction ℤ` satisfying `|f (p^k)| ≤ (k + 1) * p^k`
at every prime power satisfies `|f n| ≤ C * n ^ (3 / 2)` for a constant `C`, so its Dirichlet
series converges absolutely at `s = 3`.
-/

private lemma bern_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    push_cast
    have h1 : 0 ≤ 1 + δ := by linarith
    calc
      1 + ((m : ℝ) + 1) * δ = (1 + (m : ℝ) * δ) + δ := by ring
      _ ≤ (1 + (m : ℝ) * δ) * (1 + δ) := by
            have hm : (0 : ℝ) ≤ (m : ℝ) * δ * δ := by positivity
            linarith
      _ ≤ (1 + δ) ^ m * (1 + δ) := mul_le_mul_of_nonneg_right ih h1
      _ = (1 + δ) ^ (m + 1) := (pow_succ _ _).symm

private lemma succ_le_two_pow (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
  have h := bern_le_pow (δ := 1) (by norm_num) k
  norm_num at h
  linarith

private lemma prime_pow_bound_large {p k : ℕ} (hp : 4 ≤ p) :
    ((k : ℝ) + 1) * (p : ℝ) ^ k ≤ ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    have h4 : (2 : ℝ) ^ 2 ≤ (p : ℝ) := by norm_num; exact_mod_cast hp
    have := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at this
  have hpow : ((k : ℝ) + 1) ≤ ((p : ℝ) ^ ((1 : ℝ) / 2)) ^ k :=
    (succ_le_two_pow k).trans (pow_le_pow_left₀ (by norm_num) h2 k)
  calc
    ((k : ℝ) + 1) * (p : ℝ) ^ k
        ≤ ((p : ℝ) ^ ((1 : ℝ) / 2)) ^ k * (p : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hpow (pow_nonneg hp0 k)
    _ = ((p : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ)) ^ k := (mul_pow _ _ _).symm
    _ = ((p : ℝ) ^ ((3 : ℝ) / 2)) ^ k := by
          congr 1
          conv_lhs => rhs; rw [← Real.rpow_one (p : ℝ)]
          rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < p))]
          norm_num
    _ = ((p : ℝ) ^ k) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ ((3 : ℝ) / 2)) k,
            ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp0, ← Real.rpow_mul hp0, mul_comm]
    _ = ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by push_cast; rfl

private lemma prime_pow_bound_small {p k : ℕ} (hp : 2 ≤ p) :
    ((k : ℝ) + 1) * (p : ℝ) ^ k ≤ 3 * ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hroot : (1 : ℝ) + 1 / 3 ≤ (p : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    have h2 : ((4 : ℝ) / 3) ^ 2 ≤ (p : ℝ) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (4 : ℝ) / 3)] at this
    linarith
  have hbern := bern_le_pow (δ := (1 : ℝ) / 3) (by norm_num) k
  have hk : (k : ℝ) + 1 ≤ 3 * ((p : ℝ) ^ ((1 : ℝ) / 2)) ^ k := by
    have h1 : (k : ℝ) + 1 ≤ 3 * (1 + (k : ℝ) * (1 / 3)) := by linarith
    have h2 : (1 + (1 : ℝ) / 3) ^ k ≤ ((p : ℝ) ^ ((1 : ℝ) / 2)) ^ k :=
      pow_le_pow_left₀ (by norm_num) hroot k
    linarith
  calc
    ((k : ℝ) + 1) * (p : ℝ) ^ k
        ≤ (3 * ((p : ℝ) ^ ((1 : ℝ) / 2)) ^ k) * (p : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hk (pow_nonneg hp0 k)
    _ = 3 * (((p : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ)) ^ k) := by rw [mul_assoc, ← mul_pow]
    _ = 3 * (((p : ℝ) ^ ((3 : ℝ) / 2)) ^ k) := by
          congr 2
          conv_lhs => rhs; rw [← Real.rpow_one (p : ℝ)]
          rw [← Real.rpow_add hp_pos]
          norm_num
    _ = 3 * ((p : ℝ) ^ k) ^ ((3 : ℝ) / 2) := by
          congr 1
          rw [← Real.rpow_natCast ((p : ℝ) ^ ((3 : ℝ) / 2)) k,
            ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp0, ← Real.rpow_mul hp0, mul_comm]
    _ = 3 * ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by push_cast; rfl

private lemma mult_bound (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative)
    (hbound : ∀ p k : ℕ, p.Prime → |(f (p ^ k) : ℝ)| ≤ (k + 1) * (p : ℝ) ^ k) :
    ∀ n : ℕ, 0 < n →
      |(f n : ℝ)| ≤ (3 : ℝ) ^ ((Finset.range 4).filter (· ∣ n)).card * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      simp only [hf.map_one, Int.cast_one, abs_one, Nat.cast_one, Real.one_rpow, mul_one]
      exact one_le_pow₀ (by norm_num)
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      let k := n.factorization p
      let a := p ^ k
      let m := n / a
      have ha_eq : a = p ^ k := rfl
      have hadvd : a ∣ n := Nat.ordProj_dvd n p
      have hmul : a * m = n := Nat.mul_div_cancel' hadvd
      have hpm : ¬ p ∣ m := by
        intro hdiv
        have h1 : p ^ (k + 1) ∣ n := by
          rw [pow_succ, ← hmul]
          exact mul_dvd_mul_left a hdiv
        have h2 := (hp.pow_dvd_iff_le_factorization hn.ne').mp h1
        omega
      have hcop : Nat.Coprime a m :=
        Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpm)
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, mul_zero] at hmul; omega
        · exact hpos
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn.ne' hpdvd
      have ha_gt : 1 < a := by
        rw [ha_eq]
        exact one_lt_pow₀ hp.one_lt hk_pos.ne'
      have hm_lt : m < n := by
        rw [← hmul]
        exact lt_mul_of_one_lt_left hm_pos ha_gt
      have hfm := ih m hm_lt hm_pos
      have hfn : (f n : ℝ) = (f a : ℝ) * (f m : ℝ) := by
        rw [← hmul]
        exact_mod_cast hf.map_mul_of_coprime hcop
      have hfa : |(f a : ℝ)| ≤ ((k : ℝ) + 1) * (p : ℝ) ^ k := by
        rw [ha_eq]
        exact hbound p k hp
      have hsub : (Finset.range 4).filter (· ∣ m) ⊆ (Finset.range 4).filter (· ∣ n) := by
        intro d hd
        simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
        exact ⟨hd.1, dvd_trans hd.2 ⟨a, by rw [mul_comm, hmul]⟩⟩
      have hpow_mul : ((a : ℝ) ^ ((3 : ℝ) / 2)) * ((m : ℝ) ^ ((3 : ℝ) / 2)) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [← Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg m)]
        congr 1
        exact_mod_cast hmul
      rw [hfn, abs_mul]
      by_cases hp4 : p < 4
      · have hp_in : p ∈ (Finset.range 4).filter (· ∣ n) := by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨hp4, hpdvd⟩
        have hp_not : p ∉ (Finset.range 4).filter (· ∣ m) := by
          simp only [Finset.mem_filter, Finset.mem_range]
          intro h
          exact hpm h.2
        have hcard : ((Finset.range 4).filter (· ∣ m)).card + 1 ≤
            ((Finset.range 4).filter (· ∣ n)).card := by
          have hss : insert p ((Finset.range 4).filter (· ∣ m)) ⊆ (Finset.range 4).filter (· ∣ n) :=
            Finset.insert_subset_iff.mpr ⟨hp_in, hsub⟩
          have hc := Finset.card_le_card hss
          rwa [Finset.card_insert_of_notMem hp_not] at hc
        have hfa' : |(f a : ℝ)| ≤ 3 * (a : ℝ) ^ ((3 : ℝ) / 2) :=
          hfa.trans (by rw [ha_eq]; exact prime_pow_bound_small hp.two_le)
        calc
          |(f a : ℝ)| * |(f m : ℝ)|
              ≤ (3 * (a : ℝ) ^ ((3 : ℝ) / 2)) *
                  ((3 : ℝ) ^ ((Finset.range 4).filter (· ∣ m)).card * (m : ℝ) ^ ((3 : ℝ) / 2)) :=
                mul_le_mul hfa' hfm (abs_nonneg _) (by positivity)
          _ = (3 : ℝ) ^ (((Finset.range 4).filter (· ∣ m)).card + 1) *
                (((a : ℝ) ^ ((3 : ℝ) / 2)) * ((m : ℝ) ^ ((3 : ℝ) / 2))) := by
                rw [pow_succ]; ring
          _ = (3 : ℝ) ^ (((Finset.range 4).filter (· ∣ m)).card + 1) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
                rw [hpow_mul]
          _ ≤ (3 : ℝ) ^ ((Finset.range 4).filter (· ∣ n)).card * (n : ℝ) ^ ((3 : ℝ) / 2) := by
                gcongr
                norm_num
      · push Not at hp4
        have hcard : ((Finset.range 4).filter (· ∣ m)).card ≤
            ((Finset.range 4).filter (· ∣ n)).card := Finset.card_le_card hsub
        have hfa' : |(f a : ℝ)| ≤ (a : ℝ) ^ ((3 : ℝ) / 2) :=
          hfa.trans (by rw [ha_eq]; exact prime_pow_bound_large hp4)
        calc
          |(f a : ℝ)| * |(f m : ℝ)|
              ≤ (a : ℝ) ^ ((3 : ℝ) / 2) *
                  ((3 : ℝ) ^ ((Finset.range 4).filter (· ∣ m)).card * (m : ℝ) ^ ((3 : ℝ) / 2)) :=
                mul_le_mul hfa' hfm (abs_nonneg _) (by positivity)
          _ = (3 : ℝ) ^ ((Finset.range 4).filter (· ∣ m)).card *
                (((a : ℝ) ^ ((3 : ℝ) / 2)) * ((m : ℝ) ^ ((3 : ℝ) / 2))) := by ring
          _ = (3 : ℝ) ^ ((Finset.range 4).filter (· ∣ m)).card * (n : ℝ) ^ ((3 : ℝ) / 2) := by
                rw [hpow_mul]
          _ ≤ (3 : ℝ) ^ ((Finset.range 4).filter (· ∣ n)).card * (n : ℝ) ^ ((3 : ℝ) / 2) := by
                gcongr
                norm_num

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1.H4 := by
  intro f hf hbound
  unfold LSeriesSummable
  have hsum : Summable (fun n : ℕ ↦ (81 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 81
  refine Summable.of_norm_bounded hsum fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hterm : LSeries.term (fun k : ℕ ↦ (f k : ℂ)) 3 n = (f n : ℂ) / (n : ℂ) ^ (3 : ℂ) :=
      LSeries.term_of_ne_zero hn _ _
    rw [hterm, norm_div]
    have hnum : ‖(f n : ℂ)‖ = |(f n : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have hden : ‖(n : ℂ) ^ (3 : ℂ)‖ = (n : ℝ) ^ (3 : ℝ) := by
      rw [Complex.norm_natCast_cpow_of_pos hn_pos (3 : ℂ)]
      norm_num
    rw [hnum, hden]
    have hcard : ((Finset.range 4).filter (· ∣ n)).card ≤ 4 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hmb : |(f n : ℝ)| ≤ 81 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      calc
        |(f n : ℝ)| ≤ (3 : ℝ) ^ ((Finset.range 4).filter (· ∣ n)).card * (n : ℝ) ^ ((3 : ℝ) / 2) :=
          mult_bound f hf hbound n hn_pos
        _ ≤ (3 : ℝ) ^ 4 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
          gcongr
          norm_num
        _ = 81 * (n : ℝ) ^ ((3 : ℝ) / 2) := by norm_num
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsplit : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_add hn_rpos]
      norm_num
    rw [hsplit, div_eq_mul_inv, mul_inv]
    calc
      |(f n : ℝ)| * (((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹)
          ≤ (81 * (n : ℝ) ^ ((3 : ℝ) / 2)) *
              (((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
            gcongr
      _ = 81 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
            have hne : (n : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_rpos _).ne'
            field_simp [hne]
