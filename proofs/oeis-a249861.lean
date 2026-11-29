import OMAStatements.S_oeis_a249861

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a249861

private def C (m : ℤ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | i + 2 => (m : ℚ) * (C m (i + 1) + C m i) / 2

private def D (m : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | i + 2 => m * (D m (i + 1) + 2 * D m i)

private lemma B_add (j m k d : ℤ) (i : ℕ) :
    B j m (k + d) i = B j m k i + (d : ℚ) * C m i := by
  have h : ∀ n : ℕ,
      B j m (k + d) n = B j m k n + (d : ℚ) * C m n ∧
      B j m (k + d) (n + 1) = B j m k (n + 1) + (d : ℚ) * C m (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp [B, C]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      simp only [B, C, ih.1, ih.2]
      ring
  exact (h i).1

private lemma C_eq_D (m : ℤ) (n : ℕ) :
    C m (n + 1) = (D m (n + 1) : ℚ) / (2 : ℚ) ^ n := by
  have h : ∀ k : ℕ,
      C m (k + 1) = (D m (k + 1) : ℚ) / (2 : ℚ) ^ k ∧
      C m (k + 2) = (D m (k + 2) : ℚ) / (2 : ℚ) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      simp [C, D]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change C m ((k + 1) + 2) = (D m ((k + 1) + 2) : ℚ) / (2 : ℚ) ^ (k + 2)
      rw [C, D, ih.1, ih.2]
      push_cast
      have h2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      field_simp [h2]
      ring
  exact (h n).1

private lemma D_odd {m : ℤ} (hm : Odd m) (n : ℕ) : Odd (D m (n + 1)) := by
  have h : ∀ k : ℕ, Odd (D m (k + 1)) ∧ Odd (D m (k + 2)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨odd_one, ?_⟩
      simpa [D] using hm
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      simp only [D]
      apply hm.mul
      exact ih.2.add_even (even_two_mul _)
  exact (h n).1

private lemma not_integral_odd_div_two_pow {u : ℤ} (hu : Odd u) (t : ℕ) :
    ¬ Integral ((u : ℚ) / (2 : ℚ) ^ (t + 1)) := by
  rintro ⟨z, hz⟩
  have h2 : (2 : ℚ) ^ (t + 1) ≠ 0 := pow_ne_zero (t + 1) two_ne_zero
  have hq : (u : ℚ) = ((z * 2 ^ (t + 1) : ℤ) : ℚ) := by
    push_cast
    exact (div_eq_iff h2).mp hz
  have hi : u = z * 2 ^ (t + 1) := Int.cast_inj.mp hq
  have hev : Even u := by
    refine ⟨z * 2 ^ t, ?_⟩
    rw [hi, pow_succ]
    ring
  exact (Int.not_even_iff_odd.mpr hu) hev

private lemma odd_half_of_not_integral_step {j m k : ℤ} {M : ℕ}
    (hM : Integral (B j m k M)) (hM1 : Integral (B j m k (M + 1)))
    (hM2 : ¬ Integral (B j m k (M + 2))) :
    ∃ u : ℤ, Odd u ∧ B j m k (M + 2) = (u : ℚ) / 2 := by
  rcases hM with ⟨a, ha⟩
  rcases hM1 with ⟨b, hb⟩
  have hB : B j m k (M + 2) = ((m * (b + a) : ℤ) : ℚ) / 2 := by
    simp only [B, ha, hb]
    push_cast
    ring
  rcases Int.even_or_odd (m * (b + a)) with ⟨c, hc⟩ | hodd
  · exfalso
    apply hM2
    refine ⟨c, ?_⟩
    rw [hB, hc]
    push_cast
    ring
  · exact ⟨m * (b + a), hodd, hB⟩

private lemma tail_odd_div_two_pow {j m k : ℤ} {M : ℕ} (hm : Odd m)
    (hM1 : Integral (B j m k (M + 1)))
    (hM2 : ∃ u : ℤ, Odd u ∧ B j m k (M + 2) = (u : ℚ) / 2) :
    ∀ t : ℕ, ∃ u : ℤ, (t ≠ 0 → Odd u) ∧ B j m k (M + 1 + t) = (u : ℚ) / (2 : ℚ) ^ t := by
  have h : ∀ t : ℕ,
      (∃ u : ℤ, (t ≠ 0 → Odd u) ∧ B j m k (M + 1 + t) = (u : ℚ) / (2 : ℚ) ^ t) ∧
      (∃ v : ℤ, Odd v ∧ B j m k (M + 1 + (t + 1)) = (v : ℚ) / (2 : ℚ) ^ (t + 1)) := by
    intro t
    induction t with
    | zero =>
      rcases hM1 with ⟨b, hb⟩
      refine ⟨⟨b, fun h0 => absurd rfl h0, ?_⟩, ?_⟩
      · simpa using hb
      · simpa using hM2
    | succ t ih =>
      rcases ih.1 with ⟨u, _, hu⟩
      rcases ih.2 with ⟨v, hv, hveq⟩
      refine ⟨⟨v, fun _ => hv, hveq⟩, ?_⟩
      refine ⟨m * (v + 2 * u), hm.mul (hv.add_even (even_two_mul u)), ?_⟩
      have hidx : M + 1 + (t + 1 + 1) = (M + 1 + t) + 2 := by omega
      have hidx1 : M + 1 + (t + 1) = (M + 1 + t) + 1 := by omega
      rw [hidx, B, ← hidx1, hveq, hu]
      push_cast
      have h2 : (2 : ℚ) ^ t ≠ 0 := pow_ne_zero t two_ne_zero
      field_simp [h2]
      ring
  intro t
  exact (h t).1

private lemma lastIntegralIndex_and_half {j m k : ℤ} {N : ℕ} (hm : Odd m)
    (hN : 1 ≤ N) (hpref : IntegralPrefix j m k N) (hnext : ¬ Integral (B j m k (N + 1))) :
    LastIntegralIndex j m k N ∧ ∃ u : ℤ, Odd u ∧ B j m k (N + 1) = (u : ℚ) / 2 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : Integral (B j m k M) := hpref M (by omega)
  have hM1 : Integral (B j m k (M + 1)) := hpref (M + 1) le_rfl
  have hhalf := odd_half_of_not_integral_step hM hM1 hnext
  refine ⟨⟨hpref, ?_⟩, hhalf⟩
  intro i hi
  have htail := tail_odd_div_two_pow hm hM1 hhalf (i - (M + 1))
  rcases htail with ⟨u, hu, heq⟩
  have hne : i - (M + 1) ≠ 0 := by omega
  have hodd : Odd u := hu hne
  obtain ⟨s, hs⟩ : ∃ s, i - (M + 1) = s + 1 := ⟨i - (M + 1) - 1, by omega⟩
  have hi_eq : M + 1 + (i - (M + 1)) = i := by omega
  rw [hi_eq, hs] at heq
  rw [heq]
  exact not_integral_odd_div_two_pow hodd s

private lemma exists_two_pow_mul_odd : ∀ d : ℕ, 0 < d → ∃ e w : ℕ, Odd w ∧ d = 2 ^ e * w := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | hodd
    · have hk : 0 < k := by omega
      have hkd : k < k + k := by omega
      obtain ⟨e, w, hw, hkw⟩ := ih k hkd hk
      refine ⟨e + 1, w, hw, ?_⟩
      rw [hkw]
      ring
    · exact ⟨0, d, hodd, by simp⟩

private lemma not_integralPrefix_between {j m r₁ k : ℤ} {N : ℕ} (hm : Odd m)
    (hN : 1 ≤ N) (hpref : IntegralPrefix j m r₁ N)
    (hk1 : r₁ < k) (hk2 : k < r₁ + 2 ^ (N - 1)) :
    ¬ IntegralPrefix j m k N := by
  set d : ℕ := (k - r₁).toNat
  have hd_pos : 0 < d := by omega
  have hd_cast : (d : ℤ) = k - r₁ := Int.toNat_of_nonneg (by omega)
  have hk_eq : k = r₁ + (d : ℤ) := by omega
  have hd_lt : d < 2 ^ (N - 1) := by
    have hlt : (d : ℤ) < (2 : ℤ) ^ (N - 1) := by omega
    exact_mod_cast hlt
  obtain ⟨e, w, hw, hdew⟩ := exists_two_pow_mul_odd d hd_pos
  have hw_pos : 1 ≤ w := by
    rcases hw with ⟨t, rfl⟩
    omega
  have he_lt : e < N - 1 := by
    by_contra hge
    push Not at hge
    have h1 : 2 ^ (N - 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hge
    have h2 : 2 ^ e ≤ 2 ^ e * w := Nat.le_mul_of_pos_right _ hw_pos
    omega
  have he2_le : e + 2 ≤ N := by omega
  intro hprefk
  rcases hpref (e + 2) he2_le with ⟨z₁, hz₁⟩
  rcases hprefk (e + 2) he2_le with ⟨z₂, hz₂⟩
  have hB : B j m k (e + 2) = B j m r₁ (e + 2) + ((d : ℤ) : ℚ) * C m (e + 2) := by
    rw [hk_eq, B_add]
  have hC : C m (e + 2) = (D m (e + 2) : ℚ) / (2 : ℚ) ^ (e + 1) := C_eq_D m (e + 1)
  have hdiff : (((w : ℤ) * D m (e + 2) : ℤ) : ℚ) / (2 : ℚ) ^ (0 + 1) = ((z₂ - z₁ : ℤ) : ℚ) := by
    have h2 : (2 : ℚ) ^ e ≠ 0 := pow_ne_zero e two_ne_zero
    have hdq : ((d : ℤ) : ℚ) = (2 : ℚ) ^ e * (w : ℚ) := by
      exact_mod_cast hdew
    rw [hz₁, hz₂, hC, hdq] at hB
    push_cast
    have hmul : (2 : ℚ) ^ e * (w : ℚ) * ((D m (e + 2) : ℚ) / (2 : ℚ) ^ (e + 1)) =
        (w : ℚ) * (D m (e + 2) : ℚ) / 2 := by
      field_simp [h2]
      ring
    linarith
  have hodd_prod : Odd ((w : ℤ) * D m (e + 2)) := by
    have hwz : Odd (w : ℤ) := by
      rcases hw with ⟨t, rfl⟩
      exact ⟨t, by push_cast; ring⟩
    exact hwz.mul (D_odd hm (e + 1))
  exact not_integral_odd_div_two_pow hodd_prod 0 ⟨z₂ - z₁, hdiff⟩

private lemma not_recordSeed_between {j m r₁ k : ℤ} {N : ℕ} (hm : Odd m)
    (hN : 1 ≤ N) (hr₁_pos : 0 < r₁) (hpref : IntegralPrefix j m r₁ N)
    (hk1 : r₁ < k) (hk2 : k < r₁ + 2 ^ (N - 1)) :
    ¬ RecordSeed j m k := by
  intro hrec
  obtain ⟨i, hi_k, hi_r₁⟩ := hrec.2 r₁ hr₁_pos hk1
  by_cases hiN : i ≤ N
  · exact hi_r₁ (fun t ht => hpref t (le_trans ht hiN))
  · have hNk : N ≤ i := by omega
    exact not_integralPrefix_between hm hN hpref hk1 hk2
      (fun t ht => hi_k t (le_trans ht hNk))

private lemma integralPrefix_shift {j m r₁ : ℤ} {N : ℕ} (hm : Odd m)
    (hN : 1 ≤ N) (hpref : IntegralPrefix j m r₁ N)
    (hhalf : ∃ u : ℤ, Odd u ∧ B j m r₁ (N + 1) = (u : ℚ) / 2) :
    IntegralPrefix j m (r₁ + 2 ^ (N - 1)) (N + 1) := by
  intro t ht
  rcases t with _ | s
  · exact ⟨j, by simp [B]⟩
  · by_cases hs : s + 1 ≤ N
    · rcases hpref (s + 1) hs with ⟨z, hz⟩
      refine ⟨z + 2 ^ (N - 1 - s) * D m (s + 1), ?_⟩
      rw [B_add, hz, C_eq_D]
      have hpow : (2 : ℚ) ^ (N - 1) = (2 : ℚ) ^ s * (2 : ℚ) ^ (N - 1 - s) := by
        rw [← pow_add]
        congr 1
        omega
      have h2 : (2 : ℚ) ^ s ≠ 0 := pow_ne_zero s two_ne_zero
      push_cast
      rw [hpow]
      field_simp [h2]
    · have hsN : s = N := by omega
      rw [hsN]
      rcases hhalf with ⟨u, hu, huB⟩
      have heven : Even (u + D m (N + 1)) := hu.add_odd (D_odd hm N)
      rcases heven with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [B_add, huB, C_eq_D]
      have hpow : (2 : ℚ) ^ N = (2 : ℚ) ^ (N - 1) * 2 := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
      have h2 : (2 : ℚ) ^ (N - 1) ≠ 0 := pow_ne_zero (N - 1) two_ne_zero
      have hcq : (u : ℚ) + (D m (N + 1) : ℚ) = (c : ℚ) + (c : ℚ) := by
        exact_mod_cast hc
      push_cast
      rw [hpow]
      field_simp [h2]
      linarith

private lemma recordSeed_shift {j m r₁ : ℤ} {N : ℕ} (hm : Odd m)
    (hN : 1 ≤ N) (hrec₁ : RecordSeed j m r₁) (hlast : LastIntegralIndex j m r₁ N)
    (hshift : IntegralPrefix j m (r₁ + 2 ^ (N - 1)) (N + 1)) :
    RecordSeed j m (r₁ + 2 ^ (N - 1)) := by
  have hr₁_pos : 0 < r₁ := hrec₁.1
  have h2pos : (0 : ℤ) < 2 ^ (N - 1) := by positivity
  refine ⟨by omega, ?_⟩
  intro k hk_pos hk_lt
  rcases lt_trichotomy k r₁ with hlt | rfl | hgt
  · obtain ⟨i, hi₁, hik⟩ := hrec₁.2 k hk_pos hlt
    have hiN : i ≤ N := by
      by_contra hgtN
      push Not at hgtN
      exact hlast.2 i hgtN (hi₁ i le_rfl)
    exact ⟨i, fun t ht => hshift t (by omega), hik⟩
  · refine ⟨N + 1, hshift, ?_⟩
    intro hpref_r₁
    exact hlast.2 (N + 1) (by omega) (hpref_r₁ (N + 1) le_rfl)
  · refine ⟨N, fun t ht => hshift t (by omega), ?_⟩
    exact not_integralPrefix_between hm hN hlast.1 hgt hk_lt

end OMA.S_oeis_a249861

theorem OMA.solution : type_of% @OMA.S_oeis_a249861.main := by
  open OMA.S_oeis_a249861 in
  intro j m _ _ hm
  refine ⟨?_, ?_⟩
  · intro k n _ hk
    rcases hk with ⟨z, hz⟩
    refine ⟨z + D m (n + 1), ?_⟩
    rw [B_add, hz, C_eq_D]
    have h2 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    push_cast
    field_simp [h2]
  · intro r₁ r₂ hconsec
    rcases hconsec with ⟨h12, hrec₁, hrec₂, hno⟩
    obtain ⟨i, _, hi_not⟩ := hrec₂.2 r₁ hrec₁.1 h12
    have hex : ∃ t : ℕ, ¬ Integral (B j m r₁ t) := by
      by_contra hall
      push Not at hall
      exact hi_not (fun t _ => hall t)
    classical
    let M : ℕ := Nat.find hex
    have hM_not : ¬ Integral (B j m r₁ M) := Nat.find_spec hex
    have hM_min : ∀ t < M, Integral (B j m r₁ t) := fun t ht =>
      not_not.mp (Nat.find_min hex ht)
    have hM0 : M ≠ 0 := by
      intro h0
      rw [h0] at hM_not
      exact hM_not ⟨j, by simp [B]⟩
    have hM1 : M ≠ 1 := by
      intro h1
      rw [h1] at hM_not
      exact hM_not ⟨r₁, by simp [B]⟩
    let N : ℕ := M - 1
    have hN : 1 ≤ N := by omega
    have hN1 : N + 1 = M := by omega
    have hpref : IntegralPrefix j m r₁ N := fun t ht => hM_min t (by omega)
    have hnext : ¬ Integral (B j m r₁ (N + 1)) := by rwa [hN1]
    obtain ⟨hlast, hhalf⟩ := lastIntegralIndex_and_half hm hN hpref hnext
    have hshift : IntegralPrefix j m (r₁ + 2 ^ (N - 1)) (N + 1) :=
      integralPrefix_shift hm hN hpref hhalf
    have hrec_shift : RecordSeed j m (r₁ + 2 ^ (N - 1)) :=
      recordSeed_shift hm hN hrec₁ hlast hshift
    refine ⟨N, hlast, ?_⟩
    rcases lt_trichotomy r₂ (r₁ + 2 ^ (N - 1)) with hlt | heq | hgt
    · exact absurd hrec₂ (not_recordSeed_between hm hN hrec₁.1 hpref h12 hlt)
    · exact heq
    · have h2pos : (0 : ℤ) < 2 ^ (N - 1) := by positivity
      exact absurd hrec_shift (hno (r₁ + 2 ^ (N - 1)) (by omega) hgt)
