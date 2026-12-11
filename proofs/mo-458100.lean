import OMAStatements.S_mo_458100

open OMA.S_mo_458100 ComplexConjugate
open scoped Pointwise BigOperators

private lemma chi_eq_conj_iff (n d e : ℕ) :
    chi n d e = conj (chi n d e) ↔ ∃ k : ℤ, 2 * K n d e = (k : ℝ) := by
  unfold chi
  have hconj : conj (Complex.exp (2 * Real.pi * Complex.I * (K n d e : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (K n d e : ℂ))) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [map_ofNat, mul_comm, mul_left_comm, mul_assoc]
  rw [hconj, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : (2 * Real.pi * Complex.I) * (2 * (K n d e : ℂ) - (k : ℂ)) = 0 := by
      linear_combination hk
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : (2 * (K n d e : ℂ) - (k : ℂ)) = 0 := (mul_eq_zero.mp h1).resolve_left hpi
    have h3 : ((2 * K n d e - (k : ℝ) : ℝ) : ℂ) = 0 := by
      simpa using h2
    have h4 : 2 * K n d e - (k : ℝ) = 0 := Complex.ofReal_eq_zero.mp h3
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hk' : (2 * (K n d e : ℂ)) = (k : ℂ) := by
      exact_mod_cast hk
    linear_combination 2 * Real.pi * Complex.I * hk'

private lemma K_zero_right (n a : ℕ) : K n a 1 = 0 := by
  simp [K]

private lemma K_zero_left (n b : ℕ) : K n 1 b = 0 := by
  simp [K]

private lemma K_mul_coprime {d m x y e₁ e₂ : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hcop : Nat.Coprime d m)
    (hx : x ∣ d) (hy : y ∣ m) (he₁ : e₁ ∣ d) (he₂ : e₂ ∣ m) :
    K (d * m) (x * y) (e₁ * e₂) = K d x e₁ + K m y e₂ := by
  have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos hx hd
  have hy_pos : 0 < y := Nat.pos_of_dvd_of_pos hy hm
  have he₁_pos : 0 < e₁ := Nat.pos_of_dvd_of_pos he₁ hd
  have he₂_pos : 0 < e₂ := Nat.pos_of_dvd_of_pos he₂ hm
  have hcop_xy : Nat.Coprime x y := hcop.coprime_dvd_left hx |>.coprime_dvd_right hy
  have hcop_xe₂ : Nat.Coprime x e₂ := hcop.coprime_dvd_left hx |>.coprime_dvd_right he₂
  have hcop_ye₁ : Nat.Coprime y e₁ := hcop.symm.coprime_dvd_left hy |>.coprime_dvd_right he₁
  have hgcd_eq : Nat.gcd (x * y) (e₁ * e₂) = Nat.gcd x e₁ * Nat.gcd y e₂ := by
    have h1 : Nat.gcd (x * y) (e₁ * e₂) = Nat.gcd (x * y) e₁ * Nat.gcd (x * y) e₂ :=
      Nat.Coprime.gcd_mul _ (hcop.coprime_dvd_left he₁ |>.coprime_dvd_right he₂)
    rw [h1, hcop_ye₁.gcd_mul_right_cancel x, hcop_xe₂.gcd_mul_left_cancel y]
  have hcop_g : Nat.Coprime (Nat.gcd x e₁) (Nat.gcd y e₂) :=
    hcop.coprime_dvd_left (Nat.dvd_trans (Nat.gcd_dvd_left x e₁) hx)
      |>.coprime_dvd_right (Nat.dvd_trans (Nat.gcd_dvd_left y e₂) hy)
  have hpf_eq : (Nat.gcd (x * y) (e₁ * e₂)).primeFactors =
      (Nat.gcd x e₁).primeFactors ∪ (Nat.gcd y e₂).primeFactors := by
    rw [hgcd_eq, Nat.primeFactors_mul (Nat.gcd_ne_zero_left hx_pos.ne') (Nat.gcd_ne_zero_left hy_pos.ne')]
  have hdisj : Disjoint (Nat.gcd x e₁).primeFactors (Nat.gcd y e₂).primeFactors :=
    Nat.Coprime.disjoint_primeFactors hcop_g
  unfold K
  rw [hpf_eq, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_d : p ∣ d := Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.gcd_dvd_left x e₁)) hx
    have hp_not_m : ¬ p ∣ m := fun hm_dvd =>
      hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_d hm_dvd)
    have hp_not_y : ¬ p ∣ y := fun h => hp_not_m (Nat.dvd_trans h hy)
    have hp_not_e₂ : ¬ p ∣ e₂ := fun h => hp_not_m (Nat.dvd_trans h he₂)
    rw [padicValNat.mul hx_pos.ne' hy_pos.ne', padicValNat.eq_zero_of_not_dvd hp_not_y, add_zero,
        padicValNat.mul he₁_pos.ne' he₂_pos.ne', padicValNat.eq_zero_of_not_dvd hp_not_e₂, add_zero,
        padicValNat.mul hd.ne' hm.ne', padicValNat.eq_zero_of_not_dvd hp_not_m, add_zero]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_m : p ∣ m := Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.gcd_dvd_left y e₂)) hy
    have hp_not_d : ¬ p ∣ d := fun hd_dvd =>
      hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd_dvd hp_m)
    have hp_not_x : ¬ p ∣ x := fun h => hp_not_d (Nat.dvd_trans h hx)
    have hp_not_e₁ : ¬ p ∣ e₁ := fun h => hp_not_d (Nat.dvd_trans h he₁)
    rw [padicValNat.mul hx_pos.ne' hy_pos.ne', padicValNat.eq_zero_of_not_dvd hp_not_x, zero_add,
        padicValNat.mul he₁_pos.ne' he₂_pos.ne', padicValNat.eq_zero_of_not_dvd hp_not_e₁, zero_add,
        padicValNat.mul hd.ne' hm.ne', padicValNat.eq_zero_of_not_dvd hp_not_d, zero_add]

private lemma dvd_mul_decomp {d m e : ℕ} (hcop : Nat.Coprime d m) (he : e ∣ d * m) :
    Nat.gcd e d * Nat.gcd e m = e := by
  have h1 : Nat.gcd e d * Nat.gcd e m = Nat.gcd e (d * m) := (hcop.gcd_mul e).symm
  rw [h1, Nat.gcd_eq_left he]

theorem OMA.solution : type_of% @OMA.S_mo_458100.main := by
  constructor
  · intro n hn d hdU
    rcases hdU with ⟨hd_dvd, hcop⟩
    set m := n / d
    have hdm : d * m = n := Nat.mul_div_cancel' hd_dvd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
      rw [hm0, mul_zero] at hdm
      omega
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      refine ⟨hdm ▸ mul_dvd_mul hx.1 hy.1, fun e he => ?_⟩
      rw [← hdm] at he ⊢
      have he_eq := dvd_mul_decomp hcop he
      have hK := K_mul_coprime hd_pos hm_pos hcop hx.1 hy.1 (Nat.gcd_dvd_right e d) (Nat.gcd_dvd_right e m)
      rw [he_eq] at hK
      have hchi : chi (d * m) (x * y) e = chi d x (Nat.gcd e d) * chi m y (Nat.gcd e m) := by
        unfold chi
        rw [hK, Complex.ofReal_add, mul_add, Complex.exp_add]
      rw [hchi, map_mul, ← hx.2 (Nat.gcd e d) (Nat.gcd_dvd_right e d),
        ← hy.2 (Nat.gcd e m) (Nat.gcd_dvd_right e m)]
    · intro hz
      have hz_dm : z ∣ d * m := hdm.symm ▸ hz.1
      set x := Nat.gcd z d
      set y := Nat.gcd z m
      have hxy : x * y = z := dvd_mul_decomp hcop hz_dm
      have hx_dvd : x ∣ d := Nat.gcd_dvd_right z d
      have hy_dvd : y ∣ m := Nat.gcd_dvd_right z m
      refine ⟨x, ⟨hx_dvd, fun e₁ he₁ => ?_⟩, y, ⟨hy_dvd, fun e₂ he₂ => ?_⟩, hxy⟩
      · have hK := K_mul_coprime hd_pos hm_pos hcop hx_dvd hy_dvd he₁ (one_dvd m)
        rw [hxy, mul_one, K_zero_right, add_zero, hdm] at hK
        have hchi : chi d x e₁ = chi n z e₁ := by unfold chi; rw [hK]
        rw [hchi]
        exact hz.2 e₁ (Nat.dvd_trans he₁ hd_dvd)
      · have hK := K_mul_coprime hd_pos hm_pos hcop hx_dvd hy_dvd (one_dvd d) he₂
        rw [hxy, one_mul, K_zero_right, zero_add, hdm] at hK
        have hchi : chi m y e₂ = chi n z e₂ := by unfold chi; rw [hK]
        rw [hchi]
        exact hz.2 e₂ (Nat.dvd_trans he₂ (hdm ▸ dvd_mul_left m d))
  · intro p a hp
    have : Fact p.Prime := ⟨hp⟩
    ext d
    have h1_mem : 1 ∈ C (p ^ a) := by
      refine ⟨one_dvd _, fun e _ => ?_⟩
      simp [chi, K_zero_left]
    by_cases ha : Even a
    · simp only [ha, ↓reduceIte, Set.mem_singleton_iff]
      constructor
      · intro hd
        obtain ⟨b, hba, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd.1
        by_cases hb0 : b = 0
        · simp [hb0]
        · exfalso
          have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
          have ha_pos : 0 < a := lt_of_lt_of_le hb_pos hba
          have hp_dvd : p ∣ p ^ a := dvd_pow_self p ha_pos.ne'
          have hcond := (chi_eq_conj_iff (p ^ a) (p ^ b) p).mp (hd.2 p hp_dvd)
          rcases hcond with ⟨k, hk⟩
          have hgcd : Nat.gcd (p ^ b) p = p := by
            rw [Nat.gcd_eq_right (dvd_pow_self p hb_pos.ne')]
          have hK : K (p ^ a) (p ^ b) p = (b : ℝ) / ((a : ℝ) + 1) := by
            unfold K
            rw [hgcd, hp.primeFactors, Finset.sum_singleton,
                padicValNat.prime_pow b, padicValNat.self hp.one_lt, padicValNat.prime_pow a]
            simp
          rw [hK] at hk
          have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
          have hk_mul : 2 * (b : ℝ) = (k : ℝ) * ((a : ℝ) + 1) := by
            rw [← mul_div_assoc] at hk
            exact (div_eq_iff ha1_pos.ne').mp hk
          have hk_int : (2 * b : ℤ) = k * (a + 1 : ℤ) := by exact_mod_cast hk_mul
          have hk_pos : 0 < k := by nlinarith
          have hk_lt : k < 2 := by nlinarith
          have hk1 : k = 1 := by omega
          rw [hk1, one_mul] at hk_int
          rcases ha with ⟨m, rfl⟩
          omega
      · rintro rfl
        exact h1_mem
    · simp only [ha, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hd
        obtain ⟨b, hba, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd.1
        by_cases hb0 : b = 0
        · left; simp [hb0]
        · right
          have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
          have ha_pos : 0 < a := lt_of_lt_of_le hb_pos hba
          have hp_dvd : p ∣ p ^ a := dvd_pow_self p ha_pos.ne'
          have hcond := (chi_eq_conj_iff (p ^ a) (p ^ b) p).mp (hd.2 p hp_dvd)
          rcases hcond with ⟨k, hk⟩
          have hgcd : Nat.gcd (p ^ b) p = p := by
            rw [Nat.gcd_eq_right (dvd_pow_self p hb_pos.ne')]
          have hK : K (p ^ a) (p ^ b) p = (b : ℝ) / ((a : ℝ) + 1) := by
            unfold K
            rw [hgcd, hp.primeFactors, Finset.sum_singleton,
                padicValNat.prime_pow b, padicValNat.self hp.one_lt, padicValNat.prime_pow a]
            simp
          rw [hK] at hk
          have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
          have hk_mul : 2 * (b : ℝ) = (k : ℝ) * ((a : ℝ) + 1) := by
            rw [← mul_div_assoc] at hk
            exact (div_eq_iff ha1_pos.ne').mp hk
          have hk_int : (2 * b : ℤ) = k * (a + 1 : ℤ) := by exact_mod_cast hk_mul
          have hk_pos : 0 < k := by nlinarith
          have hk_lt : k < 2 := by nlinarith
          have hk1 : k = 1 := by omega
          rw [hk1, one_mul] at hk_int
          have hb_eq : b = (a + 1) / 2 := by omega
          rw [hb_eq]
      · rintro (rfl | rfl)
        · exact h1_mem
        · have hodd : Odd a := Nat.not_even_iff_odd.mp ha
          rcases hodd with ⟨m, rfl⟩
          have hb_eq : (2 * m + 1 + 1) / 2 = m + 1 := by omega
          rw [hb_eq]
          refine ⟨pow_dvd_pow p (by omega), fun e he => ?_⟩
          rw [chi_eq_conj_iff]
          obtain ⟨c, hca, rfl⟩ := (Nat.dvd_prime_pow hp).mp he
          by_cases hc0 : c = 0
          · refine ⟨0, ?_⟩
            simp [hc0, K_zero_right]
          · refine ⟨(c : ℤ), ?_⟩
            have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
            have hgcd_pf : (Nat.gcd (p ^ (m + 1)) (p ^ c)).primeFactors = {p} := by
              have hle : min (m + 1) c > 0 := lt_min (Nat.succ_pos m) hc_pos
              have hgcd_eq : Nat.gcd (p ^ (m + 1)) (p ^ c) = p ^ min (m + 1) c := by
                rw [Nat.gcd_eq_iff]
                refine ⟨pow_dvd_pow p (min_le_left _ _), pow_dvd_pow p (min_le_right _ _), fun k hk1 hk2 => ?_⟩
                obtain ⟨r, hr1, rfl⟩ := (Nat.dvd_prime_pow hp).mp hk1
                obtain ⟨s, hs2, hrs⟩ := (Nat.dvd_prime_pow hp).mp hk2
                have hreq : r = s := Nat.pow_right_injective hp.two_le hrs
                subst hreq
                exact pow_dvd_pow p (le_min hr1 hs2)
              rw [hgcd_eq, Nat.primeFactors_pow p hle.ne', hp.primeFactors]
            unfold K
            rw [hgcd_pf, Finset.sum_singleton,
                padicValNat.prime_pow (m + 1), padicValNat.prime_pow c,
                padicValNat.prime_pow (2 * m + 1)]
            push_cast
            have hden : (2 * (m : ℝ) + 1 + 1) ≠ 0 := by positivity
            field_simp [hden]
            ring
