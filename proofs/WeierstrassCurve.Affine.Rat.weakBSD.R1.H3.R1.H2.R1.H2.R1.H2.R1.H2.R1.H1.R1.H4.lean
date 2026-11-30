import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4`:
A multiplicative function `f : ArithmeticFunction ℤ` satisfying `|f (p^k)| ≤ (k + 1) * √p ^ k`
at every prime power satisfies `|f n| ≤ C * n ^ (1 / 2 + ε)` for every `ε > 0`, so its Dirichlet
series converges absolutely whenever `3 / 2 < s.re`.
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

private lemma prime_pow_bound_large {p k : ℕ} {ε : ℝ} (hp : 2 ≤ p)
    (hbig : (2 : ℝ) ≤ (p : ℝ) ^ ε) :
    ((k : ℝ) + 1) * Real.sqrt (p : ℝ) ^ k ≤ ((p ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpow : ((k : ℝ) + 1) ≤ ((p : ℝ) ^ ε) ^ k :=
    (succ_le_two_pow k).trans (pow_le_pow_left₀ (by norm_num) hbig k)
  calc
    ((k : ℝ) + 1) * Real.sqrt (p : ℝ) ^ k
        ≤ ((p : ℝ) ^ ε) ^ k * ((p : ℝ) ^ ((1 : ℝ) / 2)) ^ k := by
          rw [Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_right hpow (pow_nonneg (Real.rpow_nonneg hp0 _) k)
    _ = ((p : ℝ) ^ ε * (p : ℝ) ^ ((1 : ℝ) / 2)) ^ k := (mul_pow _ _ _).symm
    _ = ((p : ℝ) ^ ((1 : ℝ) / 2 + ε)) ^ k := by
          congr 1
          rw [← Real.rpow_add hp_pos, add_comm]
    _ = ((p : ℝ) ^ k) ^ ((1 : ℝ) / 2 + ε) := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ ((1 : ℝ) / 2 + ε)) k,
            ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp0, ← Real.rpow_mul hp0, mul_comm]
    _ = ((p ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε) := by push_cast; rfl

private lemma prime_pow_bound_small {p k : ℕ} {ε : ℝ} (hε : 0 < ε) (hp : 2 ≤ p) :
    ((k : ℝ) + 1) * Real.sqrt (p : ℝ) ^ k ≤
      max 1 (((2 : ℝ) ^ ε - 1)⁻¹) * ((p ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  let δ : ℝ := (2 : ℝ) ^ ε - 1
  have hδ_pos : 0 < δ := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
    linarith
  have hroot : 1 + δ ≤ (p : ℝ) ^ ε := by
    have : 1 + δ = (2 : ℝ) ^ ε := by ring
    rw [this]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le
  have hbern := bern_le_pow hδ_pos.le k
  let C0 : ℝ := max 1 δ⁻¹
  have hC0_ge1 : 1 ≤ C0 := le_max_left _ _
  have hC0_ge_inv : δ⁻¹ ≤ C0 := le_max_right _ _
  have hk : (k : ℝ) + 1 ≤ C0 * ((p : ℝ) ^ ε) ^ k := by
    have h1 : (k : ℝ) + 1 ≤ C0 * (1 + (k : ℝ) * δ) := by
      have hmul : (k : ℝ) ≤ C0 * ((k : ℝ) * δ) := by
        calc
          (k : ℝ) = δ⁻¹ * ((k : ℝ) * δ) := by field_simp [hδ_pos.ne']
          _ ≤ C0 * ((k : ℝ) * δ) := mul_le_mul_of_nonneg_right hC0_ge_inv (by positivity)
      linarith
    have h2 : (1 + δ) ^ k ≤ ((p : ℝ) ^ ε) ^ k :=
      pow_le_pow_left₀ (by linarith) hroot k
    have hC0_nn : 0 ≤ C0 := by linarith
    calc
      (k : ℝ) + 1 ≤ C0 * (1 + (k : ℝ) * δ) := h1
      _ ≤ C0 * (1 + δ) ^ k := mul_le_mul_of_nonneg_left hbern hC0_nn
      _ ≤ C0 * ((p : ℝ) ^ ε) ^ k := mul_le_mul_of_nonneg_left h2 hC0_nn
  calc
    ((k : ℝ) + 1) * Real.sqrt (p : ℝ) ^ k
        ≤ (C0 * ((p : ℝ) ^ ε) ^ k) * ((p : ℝ) ^ ((1 : ℝ) / 2)) ^ k := by
          rw [Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_right hk (pow_nonneg (Real.rpow_nonneg hp0 _) k)
    _ = C0 * (((p : ℝ) ^ ε * (p : ℝ) ^ ((1 : ℝ) / 2)) ^ k) := by rw [mul_assoc, ← mul_pow]
    _ = C0 * (((p : ℝ) ^ ((1 : ℝ) / 2 + ε)) ^ k) := by
          congr 2
          rw [← Real.rpow_add hp_pos, add_comm]
    _ = C0 * ((p : ℝ) ^ k) ^ ((1 : ℝ) / 2 + ε) := by
          congr 1
          rw [← Real.rpow_natCast ((p : ℝ) ^ ((1 : ℝ) / 2 + ε)) k,
            ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp0, ← Real.rpow_mul hp0, mul_comm]
    _ = C0 * ((p ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε) := by push_cast; rfl

private lemma mult_bound (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative)
    (hbound : ∀ p k : ℕ, p.Prime → |(f (p ^ k) : ℝ)| ≤ (k + 1) * Real.sqrt p ^ k)
    {ε : ℝ} (hε : 0 < ε) :
    let M : ℕ := Nat.ceil ((2 : ℝ) ^ ε⁻¹) + 1
    let C0 : ℝ := max 1 (((2 : ℝ) ^ ε - 1)⁻¹)
    ∀ n : ℕ, 0 < n →
      |(f n : ℝ)| ≤ C0 ^ ((Finset.range M).filter (· ∣ n)).card * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  intro M C0 n
  have hC0_ge1 : 1 ≤ C0 := le_max_left _ _
  have hC0_nn : 0 ≤ C0 := by linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      simp only [hf.map_one, Int.cast_one, abs_one, Nat.cast_one, Real.one_rpow, mul_one]
      exact one_le_pow₀ hC0_ge1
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
      have hfa : |(f a : ℝ)| ≤ ((k : ℝ) + 1) * Real.sqrt (p : ℝ) ^ k := by
        rw [ha_eq]
        exact hbound p k hp
      have hsub : (Finset.range M).filter (· ∣ m) ⊆ (Finset.range M).filter (· ∣ n) := by
        intro d hd
        simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
        exact ⟨hd.1, dvd_trans hd.2 ⟨a, by rw [mul_comm, hmul]⟩⟩
      have hpow_mul : ((a : ℝ) ^ ((1 : ℝ) / 2 + ε)) * ((m : ℝ) ^ ((1 : ℝ) / 2 + ε)) =
          (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
        rw [← Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg m)]
        congr 1
        exact_mod_cast hmul
      rw [hfn, abs_mul]
      by_cases hpM : p < M
      · have hp_in : p ∈ (Finset.range M).filter (· ∣ n) := by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨hpM, hpdvd⟩
        have hp_not : p ∉ (Finset.range M).filter (· ∣ m) := by
          simp only [Finset.mem_filter, Finset.mem_range]
          intro h
          exact hpm h.2
        have hcard : ((Finset.range M).filter (· ∣ m)).card + 1 ≤
            ((Finset.range M).filter (· ∣ n)).card := by
          have hss : insert p ((Finset.range M).filter (· ∣ m)) ⊆ (Finset.range M).filter (· ∣ n) :=
            Finset.insert_subset_iff.mpr ⟨hp_in, hsub⟩
          have hc := Finset.card_le_card hss
          rwa [Finset.card_insert_of_notMem hp_not] at hc
        have hfa' : |(f a : ℝ)| ≤ C0 * (a : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
          hfa.trans (by rw [ha_eq]; exact prime_pow_bound_small hε hp.two_le)
        calc
          |(f a : ℝ)| * |(f m : ℝ)|
              ≤ (C0 * (a : ℝ) ^ ((1 : ℝ) / 2 + ε)) *
                  (C0 ^ ((Finset.range M).filter (· ∣ m)).card * (m : ℝ) ^ ((1 : ℝ) / 2 + ε)) :=
                mul_le_mul hfa' hfm (abs_nonneg _) (by positivity)
          _ = C0 ^ (((Finset.range M).filter (· ∣ m)).card + 1) *
                (((a : ℝ) ^ ((1 : ℝ) / 2 + ε)) * ((m : ℝ) ^ ((1 : ℝ) / 2 + ε))) := by
                rw [pow_succ]; ring
          _ = C0 ^ (((Finset.range M).filter (· ∣ m)).card + 1) * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
                rw [hpow_mul]
          _ ≤ C0 ^ ((Finset.range M).filter (· ∣ n)).card * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
                gcongr
      · push Not at hpM
        have hbig : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
          have hceil : (2 : ℝ) ^ ε⁻¹ ≤ (p : ℝ) := by
            have h1 : (2 : ℝ) ^ ε⁻¹ ≤ (Nat.ceil ((2 : ℝ) ^ ε⁻¹) : ℝ) := Nat.le_ceil _
            have h2 : (Nat.ceil ((2 : ℝ) ^ ε⁻¹) : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ ε⁻¹) ≤ p)
            exact h1.trans h2
          have h3 := Real.rpow_le_rpow (by positivity) hceil hε.le
          rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ hε.ne', Real.rpow_one] at h3
        have hcard : ((Finset.range M).filter (· ∣ m)).card ≤
            ((Finset.range M).filter (· ∣ n)).card := Finset.card_le_card hsub
        have hfa' : |(f a : ℝ)| ≤ (a : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
          hfa.trans (by rw [ha_eq]; exact prime_pow_bound_large hp.two_le hbig)
        calc
          |(f a : ℝ)| * |(f m : ℝ)|
              ≤ (a : ℝ) ^ ((1 : ℝ) / 2 + ε) *
                  (C0 ^ ((Finset.range M).filter (· ∣ m)).card * (m : ℝ) ^ ((1 : ℝ) / 2 + ε)) :=
                mul_le_mul hfa' hfm (abs_nonneg _) (by positivity)
          _ = C0 ^ ((Finset.range M).filter (· ∣ m)).card *
                (((a : ℝ) ^ ((1 : ℝ) / 2 + ε)) * ((m : ℝ) ^ ((1 : ℝ) / 2 + ε))) := by ring
          _ = C0 ^ ((Finset.range M).filter (· ∣ m)).card * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
                rw [hpow_mul]
          _ ≤ C0 ^ ((Finset.range M).filter (· ∣ n)).card * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
                gcongr

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro f hf hbound s hs
  unfold LSeriesSummable
  let ε : ℝ := (s.re - 3 / 2) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  let M : ℕ := Nat.ceil ((2 : ℝ) ^ ε⁻¹) + 1
  let C0 : ℝ := max 1 (((2 : ℝ) ^ ε - 1)⁻¹)
  have hC0_ge1 : 1 ≤ C0 := le_max_left _ _
  let α : ℝ := s.re - (1 / 2 + ε)
  have hα : 1 < α := by
    dsimp [α, ε]
    linarith
  have hsum : Summable (fun n : ℕ ↦ C0 ^ M * ((n : ℝ) ^ α)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hα).mul_left (C0 ^ M)
  refine Summable.of_norm_bounded hsum fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp only [LSeries.term, ↓reduceIte, norm_zero, Nat.cast_zero]
    rw [Real.zero_rpow (by linarith : α ≠ 0)]
    simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hterm : LSeries.term (fun k : ℕ ↦ (f k : ℂ)) s n = (f n : ℂ) / (n : ℂ) ^ s :=
      LSeries.term_of_ne_zero hn _ _
    rw [hterm, norm_div]
    have hnum : ‖(f n : ℂ)‖ = |(f n : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have hden : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re :=
      Complex.norm_natCast_cpow_of_pos hn_pos s
    rw [hnum, hden]
    have hcard : ((Finset.range M).filter (· ∣ n)).card ≤ M :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hmb : |(f n : ℝ)| ≤ C0 ^ M * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
      calc
        |(f n : ℝ)| ≤ C0 ^ ((Finset.range M).filter (· ∣ n)).card * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
          mult_bound f hf hbound hε n hn_pos
        _ ≤ C0 ^ M * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by gcongr
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsplit : (n : ℝ) ^ s.re = (n : ℝ) ^ ((1 : ℝ) / 2 + ε) * (n : ℝ) ^ α := by
      rw [← Real.rpow_add hn_rpos]
      congr 1
      dsimp [α]
      ring
    rw [hsplit, div_eq_mul_inv, mul_inv]
    calc
      |(f n : ℝ)| * (((n : ℝ) ^ ((1 : ℝ) / 2 + ε))⁻¹ * ((n : ℝ) ^ α)⁻¹)
          ≤ (C0 ^ M * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)) *
              (((n : ℝ) ^ ((1 : ℝ) / 2 + ε))⁻¹ * ((n : ℝ) ^ α)⁻¹) := by
            gcongr
      _ = C0 ^ M * ((n : ℝ) ^ α)⁻¹ := by
            have hne : (n : ℝ) ^ ((1 : ℝ) / 2 + ε) ≠ 0 := (Real.rpow_pos_of_pos hn_rpos _).ne'
            field_simp [hne]
