import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3
import Mathlib

/-! Eliminates Mersenne prime divisors `t > 3` of `2 ^ a + 1`, enforces cutoff preservation
`4096 * (Ω c + 1) < y` for shift suppliers `t ∣ 1 + y`, and splits `R3.H3` into `c = 1` and `3 ≤ c`. -/

-- Credit: @joshuadc11

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3_H3_R1

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

lemma mersenne_dvd_seed_eq_three {t a : ℕ} (ht : t.Prime) (ht3 : 3 ≤ t)
    (hmers : ordCompl[2] (1 + t) = 1) (hd : t ∣ 2 ^ a + 1) : t = 3 := by
  have hmul : 2 ^ (1 + t).factorization 2 * ordCompl[2] (1 + t) = 1 + t :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
  rw [hmers, mul_one] at hmul
  set k := (1 + t).factorization 2
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    have : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rcases eq_or_lt_of_le hk2 with hk_eq | hk3
  · rw [← hk_eq] at hmul
    omega
  · exfalso
    have hk_odd : Odd k := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨m, hm⟩
      have hm2 : 2 ≤ m := by omega
      have hpow_ge : 4 ≤ 2 ^ m := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hm2
        simpa using this
      have hfac : (2 ^ m - 1) * (2 ^ m + 1) = t := by
        have hk_eq' : k = 2 * m := by omega
        have hsq : (2 ^ m) ^ 2 = 2 ^ k := by rw [hk_eq', mul_comm, pow_mul]
        zify [show 1 ≤ 2 ^ m by omega, show 1 ≤ 2 ^ k by omega]
        linarith
      rcases ht.eq_one_or_self_of_dvd (2 ^ m - 1) ⟨2 ^ m + 1, hfac.symm⟩ with h1 | hself
      · omega
      · nlinarith
    let : Fact t.Prime := ⟨ht⟩
    have h2k : (2 : ZMod t) ^ k = 1 := by
      have hcast : ((1 + t : ℕ) : ZMod t) = (2 ^ k : ℕ) := by rw [hmul]
      push_cast at hcast
      simpa using hcast.symm
    have h2a : (2 : ZMod t) ^ a = -1 := by
      have hz : ((2 ^ a + 1 : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      push_cast at hz
      linear_combination hz
    have h1 : (2 : ZMod t) ^ (a * k) = -1 := by
      rw [pow_mul, h2a, hk_odd.neg_one_pow]
    have h2 : (2 : ZMod t) ^ (a * k) = 1 := by
      rw [mul_comm, pow_mul, h2k, one_pow]
    have hne : (-1 : ZMod t) ≠ 1 := by
      intro heq
      have h0 : ((2 : ℕ) : ZMod t) = 0 := by push_cast; linear_combination -heq
      have h2d : t ∣ 2 := (ZMod.natCast_eq_zero_iff 2 t).mp h0
      have := Nat.le_of_dvd (by decide : 0 < 2) h2d
      omega
    exact hne (h1.symm.trans h2)

lemma mersenne_not_dvd_two_pow_add_one {t a c : ℕ} (ht : t.Prime)
    (hmers : ordCompl[2] (1 + t) = 1) (hc : 3 ≤ c) (hct : c + 1 < t) :
    ¬ t ∣ 2 ^ a + 1 := by
  intro hd
  have h3 : t = 3 := mersenne_dvd_seed_eq_three ht (by omega) hmers hd
  omega

lemma y_gt_cutoff {t y b cutoff : ℕ} (hy_prime : y.Prime) (hy_ndvd : ¬ y ∣ b)
    (hb_even : 2 ∣ b) (ht_cut : cutoff < t) (ht_dvd : t ∣ 1 + y)
    (hcut_even : 2 ∣ cutoff) : cutoff < y := by
  have hy2 : y ≠ 2 := fun h => hy_ndvd (h ▸ hb_even)
  have hy_odd : y % 2 = 1 := Nat.odd_iff.mp (hy_prime.odd_of_ne_two hy2)
  have hle : t ≤ 1 + y := Nat.le_of_dvd (by omega) ht_dvd
  have hcut_le : cutoff ≤ y := by omega
  have hne : y ≠ cutoff := by
    rintro rfl
    omega
  omega

def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Finset.Icc 3 4096 → 4 ≤ A.card →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      5 ≤ a → S.filter (· ≤ 4096) = A → S ⊆ Finset.Icc 3 (2 ^ a + 1) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
      (2 ^ a + 1) * (∏ q ∈ S, (1 + q)) = 2 ^ (a + 1) * (∏ q ∈ S, q) →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
        ((S.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1) →
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → M < min p r →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1 ∧ 4096 < t ∧
        ∃ y ∈ S, 4096 < y ∧ t ∣ 1 + y)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → 3 ≤ c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 3 (4096 * (Ω c + 1)) → 4 ≤ A.card →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → S.filter (· ≤ 4096 * (Ω c + 1)) = A → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
        ((S.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1) →
      (∀ t ∈ S, c + 1 < t → ordCompl[2] (1 + t) = 1 → ¬ t ∣ 2 ^ a + 1) →
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → M < min p r →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1 ∧ 4096 * (Ω c + 1) < t ∧
        ∃ y ∈ S, 4096 * (Ω c + 1) < y ∧ t ∣ 1 + y)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3.H3 := by
  classical
  intro h1 h2 c hc hcore A hA hA4
  rcases eq_or_ne c 1 with rfl | hc1
  · have hOmega1 : Ω 1 = 0 := by simp
    have hcut1 : 4096 * (Ω 1 + 1) = 4096 := by rw [hOmega1]
    rw [hcut1] at hA
    obtain ⟨M₀, K₀, hMK⟩ := h1 A hA hA4
    refine ⟨M₀, A.card + K₀, ?_⟩
    intro a S b u ha hpref hsub hS hbal htri q hq p r hp hr hdiv hM
    rw [hcut1] at hpref
    have hb_eq : b = 2 ^ a := by dsimp [b]; ring
    have hu_eq : u = 2 ^ a + 1 := by
      dsimp [u]
      rw [hb_eq, Nat.primeFactors_prime_pow (by omega) Nat.prime_two, Finset.prod_singleton,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same, add_comm]
    have h2b_eq : 2 * b = 2 ^ (a + 1) := by rw [hb_eq, pow_succ']
    have h2b_even : 2 ∣ b := by rw [hb_eq]; exact dvd_pow_self 2 (by omega)
    have hS' : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp =>
      ⟨(hS p hp).1, fun h2 => (hS p hp).2 (h2 ▸ h2b_even)⟩
    rw [hu_eq] at hsub hbal
    rw [h2b_eq] at hbal
    have hlarge := hMK a S ha hpref hsub hS' hbal htri q hq p r hp hr hdiv hM
    have hcov : S.filter (fun t => ordCompl[2] (1 + t) = 1 ∧ 1 + 1 < t ∧
        (t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y)) ⊆
        A ∪ S.filter (fun t => ordCompl[2] (1 + t) = 1 ∧ 4096 < t ∧
          ∃ y ∈ S, 4096 < y ∧ t ∣ 1 + y) := by
      intro t ht
      obtain ⟨htS, hmers, hgt1, hsrc⟩ := Finset.mem_filter.mp ht
      by_cases hle : t ≤ 4096
      · exact Finset.mem_union_left _ (hpref ▸ Finset.mem_filter.mpr ⟨htS, hle⟩)
      · have hgt : 4096 < t := lt_of_not_ge hle
        have hnd : ¬ t ∣ 2 ^ a + 1 := fun hd => by
          have := mersenne_dvd_seed_eq_three (hS t htS).1 (by omega) hmers hd
          omega
        obtain ⟨y, hyS, hty⟩ := hsrc.resolve_left hnd
        have hy_gt := y_gt_cutoff (hS y hyS).1 (hS y hyS).2 h2b_even hgt hty (by norm_num : 2 ∣ 4096)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htS, hmers, hgt, y, hyS, hy_gt, hty⟩)
    have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    omega
  · have hc3 : 3 ≤ c := by obtain ⟨k, rfl⟩ := hc; omega
    obtain ⟨M₀, K₀, hMK⟩ := h2 c hc hc3 hcore A hA hA4
    refine ⟨M₀, A.card + K₀, ?_⟩
    intro a S b u ha hpref hsub hS hbal htri q hq p r hp hr hdiv hM
    have hno_seed : ∀ t ∈ S, c + 1 < t → ordCompl[2] (1 + t) = 1 → ¬ t ∣ 2 ^ a + 1 :=
      fun t ht hct hmers => mersenne_not_dvd_two_pow_add_one (hS t ht).1 hmers hc3 hct
    have hlarge := hMK a S ha hpref hsub hS hbal htri hno_seed q hq p r hp hr hdiv hM
    have h2b_even : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
    have hcut_even : 2 ∣ 4096 * (Ω c + 1) := dvd_mul_of_dvd_left (by norm_num) _
    have hcov : S.filter (fun t => ordCompl[2] (1 + t) = 1 ∧ c + 1 < t ∧
        (t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y)) ⊆
        A ∪ S.filter (fun t => ordCompl[2] (1 + t) = 1 ∧ 4096 * (Ω c + 1) < t ∧
          ∃ y ∈ S, 4096 * (Ω c + 1) < y ∧ t ∣ 1 + y) := by
      intro t ht
      obtain ⟨htS, hmers, hct, hsrc⟩ := Finset.mem_filter.mp ht
      by_cases hle : t ≤ 4096 * (Ω c + 1)
      · exact Finset.mem_union_left _ (hpref ▸ Finset.mem_filter.mpr ⟨htS, hle⟩)
      · have hgt : 4096 * (Ω c + 1) < t := lt_of_not_ge hle
        obtain ⟨y, hyS, hty⟩ := hsrc.resolve_left (hno_seed t htS hct hmers)
        have hy_gt := y_gt_cutoff (hS y hyS).1 (hS y hyS).2 h2b_even hgt hty hcut_even
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htS, hmers, hgt, y, hyS, hy_gt, hty⟩)
    have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3_H3_R1
