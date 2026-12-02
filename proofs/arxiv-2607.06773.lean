import OMAStatements.S_arxiv_2607_06773

-- Credit: @Oceanswave

private lemma coprime_two_pow_of_odd (e : ℕ) {q : ℕ} (hq : Odd q) : Nat.Coprime (2 ^ e) q := by
  refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).pow_left e
  rintro ⟨t, ht⟩
  rcases hq with ⟨s, hs⟩
  omega

private lemma odd_factor_pow_sub_one (a : ℕ) (ha : 1 ≤ a) (ha_odd : Odd a) :
    ∀ m : ℕ, ∃ q : ℕ, Odd q ∧ a ^ (2 * m + 1) - 1 = (a - 1) * q
  | 0 => ⟨1, odd_one, by rw [mul_zero, zero_add, pow_one, mul_one]⟩
  | m + 1 => by
    obtain ⟨q, hq, hEq⟩ := odd_factor_pow_sub_one a ha ha_odd m
    refine ⟨a ^ (2 * m + 2) + a ^ (2 * m + 1) + q, ?_, ?_⟩
    · rcases ha_odd.pow (n := 2 * m + 2) with ⟨x, hx⟩
      rcases ha_odd.pow (n := 2 * m + 1) with ⟨y, hy⟩
      rcases hq with ⟨z, hz⟩
      exact ⟨x + y + z + 1, by omega⟩
    · have hp1 : 1 ≤ a ^ (2 * m + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
      have hp2 : 1 ≤ a ^ (2 * (m + 1) + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
      zify [ha, hp1, hp2] at hEq ⊢
      calc (a : ℤ) ^ (2 * (m + 1) + 1) - 1
          = ((a : ℤ) - 1) * ((a : ℤ) ^ (2 * m + 2) + (a : ℤ) ^ (2 * m + 1)) +
              ((a : ℤ) ^ (2 * m + 1) - 1) := by ring
        _ = ((a : ℤ) - 1) * ((a : ℤ) ^ (2 * m + 2) + (a : ℤ) ^ (2 * m + 1)) +
              ((a : ℤ) - 1) * (q : ℤ) := by rw [hEq]
        _ = ((a : ℤ) - 1) * ((a : ℤ) ^ (2 * m + 2) + (a : ℤ) ^ (2 * m + 1) + (q : ℤ)) := by ring

private lemma two_pow_dvd_of_dvd_mul_odd_int {e : ℕ} {u x : ℤ} (hu : Odd u)
    (h : (2 : ℤ) ^ e ∣ u * x) : (2 : ℤ) ^ e ∣ x := by
  induction e generalizing x with
  | zero => simp
  | succ e ih =>
    have h2 : (2 : ℤ) ∣ u * x := dvd_trans ⟨(2 : ℤ) ^ e, by ring⟩ h
    have hx2 : (2 : ℤ) ∣ x := by
      rcases h2 with ⟨c, hc⟩
      rcases hu with ⟨a, ha⟩
      exact ⟨c - a * x, by
        calc x = u * x - 2 * a * x := by rw [ha]; ring
          _ = 2 * (c - a * x) := by rw [hc]; ring⟩
    rcases hx2 with ⟨x', rfl⟩
    have h' : (2 : ℤ) ^ e ∣ u * x' := by
      rcases h with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hmul : (2 : ℤ) * (u * x') = 2 * ((2 : ℤ) ^ e * c) := by
        calc (2 : ℤ) * (u * x') = u * (2 * x') := by ring
          _ = (2 : ℤ) ^ (e + 1) * c := hc
          _ = 2 * ((2 : ℤ) ^ e * c) := by ring
      exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hmul
    rcases ih h' with ⟨c, hc⟩
    exact ⟨c, by rw [hc]; ring⟩

private lemma exists_two_pow_mul_odd : ∀ d : ℕ, 0 < d →
    ∃ a m : ℕ, d = 2 ^ a * (2 * m + 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    by_cases h2 : d % 2 = 0
    · obtain ⟨a, m, hm⟩ := ih (d / 2) (by omega) (by omega)
      refine ⟨a + 1, m, ?_⟩
      have hd2 : d = 2 * (d / 2) := by omega
      rw [hd2, hm, pow_succ']
      ring
    · exact ⟨0, d / 2, by omega⟩

private lemma pow_mod_four_eq_one {R : ℕ} (hR : R % 4 = 1) : ∀ m : ℕ, R ^ m % 4 = 1
  | 0 => by norm_num
  | m + 1 => by
    rw [pow_succ, Nat.mul_mod, pow_mod_four_eq_one hR m, hR]

private lemma not_two_pow_dvd_pow_sub_one {R v m : ℕ} (hR1 : 1 ≤ R) (hR4 : R % 4 = 1)
    (hndvd : ¬ 2 ^ (v + 1) ∣ R - 1) :
    ∀ t : ℕ, ¬ 2 ^ (v + 1 + t) ∣ R ^ (2 ^ t * (2 * m + 1)) - 1
  | 0 => by
    rw [add_zero, pow_zero, one_mul]
    intro hdvd
    have hRodd : Odd R := ⟨R / 2, by omega⟩
    obtain ⟨q, hq, hEq⟩ := odd_factor_pow_sub_one R hR1 hRodd m
    rw [hEq] at hdvd
    exact hndvd ((coprime_two_pow_of_odd (v + 1) hq).dvd_of_dvd_mul_right hdvd)
  | t + 1 => by
    intro hdvd
    set u := 2 ^ t * (2 * m + 1)
    have hsplit : R ^ (2 ^ (t + 1) * (2 * m + 1)) - 1 = (R ^ u - 1) * (R ^ u + 1) := by
      have h1 : 1 ≤ R ^ u := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
      have h2 : 1 ≤ R ^ (2 ^ (t + 1) * (2 * m + 1)) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
      zify [h1, h2]
      have hexp : 2 ^ (t + 1) * (2 * m + 1) = u + u := by
        simp only [u, pow_succ']
        ring
      rw [hexp, pow_add]
      ring
    have hmod : (R ^ u + 1) % 4 = 2 := by
      have hm4 := pow_mod_four_eq_one hR4 u
      omega
    have hqodd : Odd ((R ^ u + 1) / 2) := ⟨(R ^ u + 1) / 4, by omega⟩
    have hRu : R ^ u + 1 = 2 * ((R ^ u + 1) / 2) := by omega
    rw [hsplit, hRu] at hdvd
    have hdvd' : 2 ^ (v + 1 + t) * 2 ∣ ((R ^ u - 1) * ((R ^ u + 1) / 2)) * 2 := by
      have hl : 2 ^ (v + 1 + (t + 1)) = 2 ^ (v + 1 + t) * 2 := by
        rw [← add_assoc, pow_succ]
      have hr : (R ^ u - 1) * (2 * ((R ^ u + 1) / 2)) =
          ((R ^ u - 1) * ((R ^ u + 1) / 2)) * 2 := by ring
      rw [← hl, ← hr]
      exact hdvd
    have hdvd'' : 2 ^ (v + 1 + t) ∣ (R ^ u - 1) * ((R ^ u + 1) / 2) :=
      (mul_dvd_mul_iff_right (by omega : (2 : ℕ) ≠ 0)).mp hdvd'
    exact not_two_pow_dvd_pow_sub_one hR1 hR4 hndvd t
      ((coprime_two_pow_of_odd (v + 1 + t) hqodd).dvd_of_dvd_mul_right hdvd'')

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06773.main := by
  intro k r ℓ A _ hr3 hr_odd hℓ_odd
  set v := padicValNat 2 (r ^ 2 - 1)
  set S := (Finset.range (2 ^ k)).filter fun n => ℓ * (r : ℤ) ^ n ≡ A [ZMOD 2 ^ k]
  rcases hr_odd with ⟨r', hr'⟩
  have hr_odd' : Odd r := ⟨r', hr'⟩
  have hr2_ge : 9 ≤ r ^ 2 := by nlinarith
  have hr2_ne : r ^ 2 - 1 ≠ 0 := by omega
  have hv1 : 1 ≤ v := by
    change 1 ≤ padicValNat 2 (r ^ 2 - 1)
    rw [← padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) hr2_ne, pow_one]
    refine ⟨2 * r' * (r' + 1), ?_⟩
    zify [show 1 ≤ r ^ 2 by omega]
    rw [hr']
    push_cast
    ring
  have hndvd : ¬ 2 ^ (v + 1) ∣ r ^ 2 - 1 := by
    change ¬ 2 ^ (padicValNat 2 (r ^ 2 - 1) + 1) ∣ r ^ 2 - 1
    rw [padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) hr2_ne]
    omega
  by_cases hkv : k ≤ v - 1
  · calc S.card ≤ (Finset.range (2 ^ k)).card := Finset.card_filter_le _ _
      _ = 2 ^ k := Finset.card_range _
      _ ≤ 2 ^ (v - 1) := Nat.pow_le_pow_right (by omega) hkv
  · set s := k - (v - 1)
    have hks : k = s + (v - 1) := by omega
    rcases S.eq_empty_or_nonempty with hS | ⟨n₀, hn₀⟩
    · simp [hS]
    · have hdiff : ∀ n₁ ∈ S, ∀ n₂ ∈ S, n₁ < n₂ → 2 ^ s ∣ n₂ - n₁ := by
        intro n₁ hn₁ n₂ hn₂ hlt
        have hm₁ : ℓ * (r : ℤ) ^ n₁ ≡ A [ZMOD 2 ^ k] := (Finset.mem_filter.mp hn₁).2
        have hm₂ : ℓ * (r : ℤ) ^ n₂ ≡ A [ZMOD 2 ^ k] := (Finset.mem_filter.mp hn₂).2
        have hdvdZ : (2 : ℤ) ^ k ∣ ℓ * (r : ℤ) ^ n₂ - ℓ * (r : ℤ) ^ n₁ :=
          Int.modEq_iff_dvd.mp (hm₁.trans hm₂.symm)
        set d := n₂ - n₁
        have hn₂_eq : n₂ = n₁ + d := by omega
        have hfac : ℓ * (r : ℤ) ^ n₂ - ℓ * (r : ℤ) ^ n₁ =
            (ℓ * (r : ℤ) ^ n₁) * ((r : ℤ) ^ d - 1) := by
          rw [hn₂_eq, pow_add]
          ring
        rw [hfac] at hdvdZ
        have hu_odd : Odd (ℓ * (r : ℤ) ^ n₁) := by
          have hrZ : Odd (r : ℤ) := ⟨(r' : ℤ), by rw [hr']; push_cast; ring⟩
          exact hℓ_odd.mul hrZ.pow
        have hdvdZ' : (2 : ℤ) ^ k ∣ (r : ℤ) ^ d - 1 :=
          two_pow_dvd_of_dvd_mul_odd_int hu_odd hdvdZ
        have hdvdN : 2 ^ k ∣ r ^ d - 1 := by
          have h1 : 1 ≤ r ^ d := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
          rw [← Int.natCast_dvd_natCast, Nat.cast_sub h1]
          push_cast
          exact hdvdZ'
        obtain ⟨a, m, hd⟩ := exists_two_pow_mul_odd d (by omega)
        cases a with
        | zero =>
          exfalso
          rw [pow_zero, one_mul] at hd
          rw [hd] at hdvdN
          have hdvd_v : 2 ^ v ∣ r ^ (2 * m + 1) - 1 :=
            dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvdN
          obtain ⟨q, hq, hEq⟩ := odd_factor_pow_sub_one r (by omega) hr_odd' m
          rw [hEq] at hdvd_v
          have hdvd_r1 : 2 ^ v ∣ r - 1 :=
            (coprime_two_pow_of_odd v hq).dvd_of_dvd_mul_right hdvd_v
          have hdvd_r2 : 2 ∣ r + 1 := ⟨r' + 1, by omega⟩
          have hprod_eq : (r - 1) * (r + 1) = r ^ 2 - 1 := by
            zify [show 1 ≤ r by omega, show 1 ≤ r ^ 2 by omega]
            ring
          apply hndvd
          rw [pow_succ, ← hprod_eq]
          exact mul_dvd_mul hdvd_r1 hdvd_r2
        | succ t =>
          have hd' : d = 2 * (2 ^ t * (2 * m + 1)) := by
            rw [hd, pow_succ']
            ring
          have hpow : r ^ d - 1 = (r ^ 2) ^ (2 ^ t * (2 * m + 1)) - 1 := by
            rw [hd', pow_mul]
          rw [hpow] at hdvdN
          have hR4 : r ^ 2 % 4 = 1 := by
            have hsq : r ^ 2 = 4 * (r' * (r' + 1)) + 1 := by rw [hr']; ring
            omega
          have hno := not_two_pow_dvd_pow_sub_one (m := m) (show 1 ≤ r ^ 2 by omega) hR4 hndvd t
          have hklt : k < v + 1 + t := by
            by_contra hge
            exact hno (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvdN)
          have hst : s ≤ t + 1 := by omega
          exact dvd_trans (Nat.pow_dvd_pow 2 hst) ⟨2 * m + 1, hd⟩
      have hmod_eq : ∀ n ∈ S, n % 2 ^ s = n₀ % 2 ^ s := by
        intro n hn
        rcases lt_trichotomy n n₀ with hlt | rfl | hgt
        · obtain ⟨c, hc⟩ := hdiff n hn n₀ hn₀ hlt
          have hadd : n₀ = n + 2 ^ s * c := by omega
          rw [hadd, Nat.add_mul_mod_self_left]
        · rfl
        · obtain ⟨c, hc⟩ := hdiff n₀ hn₀ n hn hgt
          have hadd : n = n₀ + 2 ^ s * c := by omega
          rw [hadd, Nat.add_mul_mod_self_left]
      calc S.card
          ≤ (Finset.range (2 ^ (v - 1))).card := by
            refine Finset.card_le_card_of_injOn (fun n => n / 2 ^ s) ?_ ?_
            · intro n hn
              have hn_lt : n < 2 ^ k :=
                Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).1
              rw [Finset.mem_coe, Finset.mem_range]
              refine Nat.div_lt_of_lt_mul ?_
              rwa [← pow_add, ← hks]
            · intro n₁ hn₁ n₂ hn₂ hdiv
              have hm1 := hmod_eq n₁ (Finset.mem_coe.mp hn₁)
              have hm2 := hmod_eq n₂ (Finset.mem_coe.mp hn₂)
              have h1 := Nat.div_add_mod n₁ (2 ^ s)
              have h2 := Nat.div_add_mod n₂ (2 ^ s)
              dsimp only at hdiv
              rw [← h1, ← h2, hdiv, hm1, hm2]
        _ = 2 ^ (v - 1) := Finset.card_range _
