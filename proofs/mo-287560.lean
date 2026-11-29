import OMAStatements.S_mo_287560
import Mathlib

open Polynomial
open OMA.S_mo_287560

private def cNat (n k : ℕ) : ℕ :=
  if 2 * k > n then 0
  else if 2 * k = n then 1
  else if k = 0 then 2 ^ (n - 1)
  else (Nat.choose (n - k) k + Nat.choose (n - k - 1) (k - 1)) * 2 ^ (n - 2 * k - 1)

private lemma two_mul_cNat {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    2 * cNat n k = (Nat.choose (n - k) k + Nat.choose (n - k - 1) (k - 1)) * 2 ^ (n - 2 * k) := by
  unfold cNat
  rw [if_neg (by omega)]
  split_ifs with heq hk0
  · have h1 : n - k = k := by omega
    have h3 : n - 2 * k = 0 := by omega
    rw [h1, h3, Nat.choose_self, Nat.choose_self, pow_zero]
  · omega
  · have hpow : 2 * 2 ^ (n - 2 * k - 1) = 2 ^ (n - 2 * k) := by
      have h : n - 2 * k = (n - 2 * k - 1) + 1 := by omega
      conv_rhs => rw [h, pow_succ']
    calc 2 * ((Nat.choose (n - k) k + Nat.choose (n - k - 1) (k - 1)) * 2 ^ (n - 2 * k - 1))
        = (Nat.choose (n - k) k + Nat.choose (n - k - 1) (k - 1)) * (2 * 2 ^ (n - 2 * k - 1)) := by
          ring
      _ = (Nat.choose (n - k) k + Nat.choose (n - k - 1) (k - 1)) * 2 ^ (n - 2 * k) := by
          rw [hpow]

private lemma choose_sum_rec {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) :
    Nat.choose (n + 2 - (k + 1)) (k + 1) + Nat.choose (n + 2 - (k + 1) - 1) k =
      (Nat.choose (n + 1 - (k + 1)) (k + 1) + Nat.choose (n + 1 - (k + 1) - 1) k) +
        (Nat.choose (n - k) k + Nat.choose (n - k - 1) (k - 1)) := by
  have h1 : Nat.choose ((n - k) + 1) (k + 1) = Nat.choose (n - k) k + Nat.choose (n - k) (k + 1) :=
    Nat.choose_succ_succ (n - k) k
  have h2 : Nat.choose ((n - k - 1) + 1) ((k - 1) + 1) =
      Nat.choose (n - k - 1) (k - 1) + Nat.choose (n - k - 1) ((k - 1) + 1) :=
    Nat.choose_succ_succ (n - k - 1) (k - 1)
  have e1 : n + 2 - (k + 1) = (n - k) + 1 := by omega
  have e2 : n + 2 - (k + 1) - 1 = (n - k - 1) + 1 := by omega
  have e3 : n + 1 - (k + 1) = n - k := by omega
  have e4 : n + 1 - (k + 1) - 1 = n - k - 1 := by omega
  have e5 : (k - 1) + 1 = k := by omega
  rw [e2, e1, e4, e3]
  rw [e5] at h2
  omega

private lemma cNat_rec (n k : ℕ) :
    cNat (n + 2) k = 2 * cNat (n + 1) k + if k = 0 then 0 else cNat n (k - 1) := by
  rcases k with _ | k
  · simp only [↓reduceIte, add_zero]
    unfold cNat
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, pow_succ']
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hgt : 2 * k > n
    · unfold cNat
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    · by_cases heq : 2 * k = n
      · unfold cNat
        rw [if_neg (by omega), if_pos (by omega)]
        rw [if_pos (by omega)]
        rw [if_neg (by omega), if_pos (by omega)]
      · have hlt : 2 * k < n := by omega
        by_cases hk0 : k = 0
        · subst hk0
          by_cases hn1 : n = 1
          · subst hn1
            rfl
          · have hn2 : 2 ≤ n := by omega
            have hc1 : cNat (n + 2) 1 = (n + 2) * 2 ^ (n - 1) := by
              unfold cNat
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              rw [show n + 2 - 1 - 1 = n by omega, show n + 2 - 1 = n + 1 by omega,
                show n + 2 - 2 * 1 - 1 = n - 1 by omega, show (1 : ℕ) - 1 = 0 by omega,
                Nat.choose_one_right, Nat.choose_zero_right]
            have hc2 : cNat (n + 1) 1 = (n + 1) * 2 ^ (n - 2) := by
              unfold cNat
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              rw [show n + 1 - 1 - 1 = n - 1 by omega, show n + 1 - 1 = n by omega,
                show n + 1 - 2 * 1 - 1 = n - 2 by omega, show (1 : ℕ) - 1 = 0 by omega,
                Nat.choose_one_right, Nat.choose_zero_right]
            have hc3 : cNat n 0 = 2 ^ (n - 1) := by
              unfold cNat
              rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
            rw [Nat.zero_add, hc1, hc2, hc3]
            have hpow : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := by
              have h : n - 1 = (n - 2) + 1 := by omega
              conv_rhs => rw [h, pow_succ']
            calc (n + 2) * 2 ^ (n - 1)
                = (n + 1) * 2 ^ (n - 1) + 2 ^ (n - 1) := by ring
              _ = (n + 1) * (2 * 2 ^ (n - 2)) + 2 ^ (n - 1) := by rw [hpow]
              _ = 2 * ((n + 1) * 2 ^ (n - 2)) + 2 ^ (n - 1) := by ring
        · have hk1 : 1 ≤ k := by omega
          suffices h2 : 2 * cNat (n + 2) (k + 1) =
              2 * (2 * cNat (n + 1) (k + 1)) + 2 * cNat n k by omega
          rw [two_mul_cNat (by omega) (by omega), two_mul_cNat (by omega) (by omega),
            two_mul_cNat hk1 (by omega)]
          have ep1 : n + 2 - 2 * (k + 1) = n - 2 * k := by omega
          have ep2 : 2 * 2 ^ (n + 1 - 2 * (k + 1)) = 2 ^ (n - 2 * k) := by
            have h : n - 2 * k = (n + 1 - 2 * (k + 1)) + 1 := by omega
            conv_rhs => rw [h, pow_succ']
          rw [ep1]
          have hch := choose_sum_rec hk1 hlt
          calc (Nat.choose (n + 2 - (k + 1)) (k + 1) +
                  Nat.choose (n + 2 - (k + 1) - 1) (k + 1 - 1)) * 2 ^ (n - 2 * k)
              = (Nat.choose (n + 2 - (k + 1)) (k + 1) +
                  Nat.choose (n + 2 - (k + 1) - 1) k) * 2 ^ (n - 2 * k) := by
                rw [Nat.add_sub_cancel]
            _ = ((Nat.choose (n + 1 - (k + 1)) (k + 1) +
                    Nat.choose (n + 1 - (k + 1) - 1) k) +
                  (Nat.choose (n - k) k +
                    Nat.choose (n - k - 1) (k - 1))) * 2 ^ (n - 2 * k) := by
                rw [hch]
            _ = (Nat.choose (n + 1 - (k + 1)) (k + 1) +
                    Nat.choose (n + 1 - (k + 1) - 1) k) * (2 * 2 ^ (n + 1 - 2 * (k + 1))) +
                  (Nat.choose (n - k) k +
                    Nat.choose (n - k - 1) (k - 1)) * 2 ^ (n - 2 * k) := by
                rw [ep2]; ring
            _ = 2 * ((Nat.choose (n + 1 - (k + 1)) (k + 1) +
                    Nat.choose (n + 1 - (k + 1) - 1) (k + 1 - 1)) *
                  2 ^ (n + 1 - 2 * (k + 1))) +
                  (Nat.choose (n - k) k +
                    Nat.choose (n - k - 1) (k - 1)) * 2 ^ (n - 2 * k) := by
                rw [Nat.add_sub_cancel]; ring

private lemma P_coeff_aux (a : ℤ) (n : ℕ) :
    (∀ d, (P a n).coeff d =
      if d ≤ n ∧ (n - d) % 2 = 0 then (cNat n ((n - d) / 2) : ℤ) * a ^ ((n - d) / 2) else 0) ∧
    (∀ d, (P a (n + 1)).coeff d =
      if d ≤ n + 1 ∧ (n + 1 - d) % 2 = 0 then
        (cNat (n + 1) ((n + 1 - d) / 2) : ℤ) * a ^ ((n + 1 - d) / 2)
      else 0) := by
  induction n with
  | zero =>
    constructor
    · intro d
      rw [P, coeff_one]
      by_cases hd : d = 0
      · subst d
        simp [cNat]
      · rw [if_neg hd, if_neg (by omega)]
    · intro d
      rw [P, coeff_X]
      by_cases hd : d = 1
      · subst d
        simp [cNat]
      · rw [if_neg (Ne.symm hd), if_neg (by omega)]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    intro d
    rw [P, coeff_add, coeff_C_mul]
    have h2 : (2 * X * P a (n + 1)).coeff d = 2 * (X * P a (n + 1)).coeff d := by
      rw [mul_assoc, show (2 : ℤ[X]) = C 2 from rfl, coeff_C_mul]
    rw [h2]
    rcases d with _ | d
    · rw [coeff_X_mul_zero, mul_zero, zero_add, ih.1 0]
      simp only [Nat.zero_le, Nat.sub_zero, true_and]
      by_cases hpar : n % 2 = 0
      · have hpar2 : (n + 2) % 2 = 0 := by omega
        rw [if_pos hpar, if_pos hpar2]
        have hc1 : cNat n (n / 2) = 1 := by
          unfold cNat
          rw [if_neg (by omega), if_pos (by omega)]
        have hc2 : cNat (n + 2) ((n + 2) / 2) = 1 := by
          unfold cNat
          rw [if_neg (by omega), if_pos (by omega)]
        have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
        rw [hc1, hc2, hdiv]
        push_cast
        ring
      · have hpar2 : (n + 2) % 2 ≠ 0 := by omega
        rw [if_neg hpar, if_neg hpar2, mul_zero]
    · rw [coeff_X_mul, ih.2 d, ih.1 (d + 1)]
      by_cases hcond : d + 1 ≤ n + 2 ∧ (n + 2 - (d + 1)) % 2 = 0
      · rw [if_pos hcond]
        have hcond1 : d ≤ n + 1 ∧ (n + 1 - d) % 2 = 0 := by omega
        rw [if_pos hcond1]
        set k := (n + 2 - (d + 1)) / 2 with hk_def
        have hk1 : (n + 1 - d) / 2 = k := by omega
        rw [hk1]
        by_cases hk0 : k = 0
        · have hnot : ¬ (d + 1 ≤ n ∧ (n - (d + 1)) % 2 = 0) := by omega
          rw [if_neg hnot, mul_zero, add_zero, hk0]
          have hrec := cNat_rec n 0
          simp only [↓reduceIte, add_zero] at hrec
          rw [hrec]
          push_cast
          ring
        · have hcond0 : d + 1 ≤ n ∧ (n - (d + 1)) % 2 = 0 := by omega
          rw [if_pos hcond0]
          have hk0' : (n - (d + 1)) / 2 = k - 1 := by omega
          rw [hk0']
          have hrec := cNat_rec n k
          rw [if_neg hk0] at hrec
          have ha_pow : a ^ k = a * a ^ (k - 1) := by
            have hksucc : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hksucc, pow_succ']
          have ha : a * ((cNat n (k - 1) : ℤ) * a ^ (k - 1)) = (cNat n (k - 1) : ℤ) * a ^ k := by
            rw [ha_pow]; ring
          rw [ha, hrec]
          push_cast
          ring
      · rw [if_neg hcond]
        have hnot1 : ¬ (d ≤ n + 1 ∧ (n + 1 - d) % 2 = 0) := by omega
        have hnot0 : ¬ (d + 1 ≤ n ∧ (n - (d + 1)) % 2 = 0) := by omega
        rw [if_neg hnot1, if_neg hnot0]
        ring

private lemma P_coeff (a : ℤ) (n d : ℕ) :
    (P a n).coeff d =
      if d ≤ n ∧ (n - d) % 2 = 0 then (cNat n ((n - d) / 2) : ℤ) * a ^ ((n - d) / 2) else 0 :=
  (P_coeff_aux a n).1 d

private lemma mul_choose_sum {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    k * (Nat.choose (n - k) k + Nat.choose (n - k - 1) (k - 1)) =
      n * Nat.choose (n - k - 1) (k - 1) := by
  have h := Nat.add_one_mul_choose_eq (n - k - 1) (k - 1)
  have e1 : (n - k - 1) + 1 = n - k := by omega
  have e2 : (k - 1) + 1 = k := by omega
  rw [e1, e2] at h
  have h1 : k * Nat.choose (n - k) k = (n - k) * Nat.choose (n - k - 1) (k - 1) := by
    rw [mul_comm, ← h]
  calc k * (Nat.choose (n - k) k + Nat.choose (n - k - 1) (k - 1))
      = k * Nat.choose (n - k) k + k * Nat.choose (n - k - 1) (k - 1) := by ring
    _ = (n - k) * Nat.choose (n - k - 1) (k - 1) + k * Nat.choose (n - k - 1) (k - 1) := by
        rw [h1]
    _ = ((n - k) + k) * Nat.choose (n - k - 1) (k - 1) := by ring
    _ = n * Nat.choose (n - k - 1) (k - 1) := by
        rw [Nat.sub_add_cancel (by omega)]

private lemma mul_cNat {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) :
    k * cNat n k = n * Nat.choose (n - k - 1) (k - 1) * 2 ^ (n - 2 * k - 1) := by
  unfold cNat
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), ← mul_assoc,
    mul_choose_sum hk hkn.le]

theorem OMA.solution : type_of% @OMA.S_mo_287560.main := by
  intro a n hn3 hgcd
  constructor
  · intro hp
    have : Fact (Nat.Prime n) := ⟨hp⟩
    ext d
    rw [coeff_map, coeff_X_pow, P_coeff]
    by_cases hd : d = n
    · subst d
      simp only [le_refl, Nat.sub_self, Nat.zero_mod, and_self, ↓reduceIte, Nat.zero_div, pow_zero,
        mul_one]
      have hc0 : cNat n 0 = 2 ^ (n - 1) := by
        unfold cNat
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
      rw [hc0]
      simp only [eq_intCast, Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat]
      have h2ne : (2 : ZMod n) ≠ 0 := by
        intro h0
        have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h0
        have hle : n ≤ 2 := Nat.le_of_dvd (by omega) hdvd
        omega
      exact ZMod.pow_card_sub_one_eq_one h2ne
    · rw [if_neg hd]
      split_ifs with hcond
      · set k := (n - d) / 2 with hk_def
        have hk1 : 1 ≤ k := by omega
        have h2k_ne : 2 * k ≠ n := by
          intro heq
          have h2dvd : 2 ∣ n := ⟨k, heq.symm⟩
          rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
        have h2k_lt : 2 * k < n := by omega
        have hmul := mul_cNat hk1 h2k_lt
        have hdvd_mul : n ∣ k * cNat n k :=
          ⟨Nat.choose (n - k - 1) (k - 1) * 2 ^ (n - 2 * k - 1), by rw [hmul]; ring⟩
        have hdvd_c : n ∣ cNat n k := by
          rcases hp.dvd_mul.mp hdvd_mul with hnk | hnc
          · have hle : n ≤ k := Nat.le_of_dvd (by omega) hnk
            omega
          · exact hnc
        have hc0 : ((cNat n k : ℤ) : ZMod n) = 0 := by
          rw [Int.cast_natCast]
          exact (ZMod.natCast_eq_zero_iff (cNat n k) n).mpr hdvd_c
        simp only [map_mul, eq_intCast, hc0, zero_mul]
      · simp
  · intro hmap
    by_contra hcomp
    have hcop_nat : Nat.Coprime a.natAbs n := by
      simpa [Int.gcd, Nat.Coprime] using hgcd
    by_cases hpar : n % 2 = 0
    · have h0 := congr_arg (fun f => f.coeff 0) hmap
      rw [coeff_map, coeff_X_pow, if_neg (by omega), P_coeff] at h0
      simp only [Nat.zero_le, Nat.sub_zero, hpar, and_self, ↓reduceIte] at h0
      have hc : cNat n (n / 2) = 1 := by
        unfold cNat
        rw [if_neg (by omega), if_pos (by omega)]
      rw [hc] at h0
      simp only [Nat.cast_one, one_mul, eq_intCast] at h0
      have hdvd_int : (n : ℤ) ∣ a ^ (n / 2) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      have hdvd_nat : n ∣ a.natAbs ^ (n / 2) := by
        have h := Int.natAbs_dvd_natAbs.mpr hdvd_int
        simpa [Int.natAbs_pow] using h
      have hcop_pow : Nat.Coprime n (a.natAbs ^ (n / 2)) :=
        hcop_nat.symm.pow_right (n / 2)
      have hn1 : n ∣ 1 := by
        have hg := Nat.dvd_gcd (dvd_refl n) hdvd_nat
        rwa [hcop_pow.gcd_eq_one] at hg
      have hle : n ≤ 1 := Nat.le_of_dvd (by omega) hn1
      omega
    · set p := n.minFac with hp_def
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_sq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
      have hp_ne2 : p ≠ 2 := by
        intro h2
        rw [h2] at hp_dvd
        omega
      have hp3 : 3 ≤ p := by
        have := hp_prime.two_le
        omega
      have h2p_lt : 2 * p < n := by
        have h3p : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
        have hsq : p * p ≤ n := by simpa [pow_two] using hp_sq
        omega
      have hd := congr_arg (fun f => f.coeff (n - 2 * p)) hmap
      rw [coeff_map, coeff_X_pow, if_neg (by omega), P_coeff] at hd
      have hcond : n - 2 * p ≤ n ∧ (n - (n - 2 * p)) % 2 = 0 := by omega
      rw [if_pos hcond] at hd
      have hdiv : (n - (n - 2 * p)) / 2 = p := by omega
      rw [hdiv] at hd
      simp only [eq_intCast] at hd
      have hdvd_int : (n : ℤ) ∣ (cNat n p : ℤ) * a ^ p :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd
      have hdvd_nat : n ∣ cNat n p * a.natAbs ^ p := by
        have h := Int.natAbs_dvd_natAbs.mpr hdvd_int
        simpa [Int.natAbs_mul, Int.natAbs_pow] using h
      have hcop_pow : Nat.Coprime n (a.natAbs ^ p) :=
        hcop_nat.symm.pow_right p
      have hndvd_c : n ∣ cNat n p := hcop_pow.dvd_of_dvd_mul_right hdvd_nat
      rcases hndvd_c with ⟨m, hm⟩
      have hmul := mul_cNat (by omega) h2p_lt
      rw [hm] at hmul
      have hcancel : p * m = Nat.choose (n - p - 1) (p - 1) * 2 ^ (n - 2 * p - 1) := by
        apply Nat.mul_left_cancel (show 0 < n by omega)
        calc n * (p * m) = p * (n * m) := by ring
          _ = n * Nat.choose (n - p - 1) (p - 1) * 2 ^ (n - 2 * p - 1) := hmul
          _ = n * (Nat.choose (n - p - 1) (p - 1) * 2 ^ (n - 2 * p - 1)) := by ring
      have hpdvd_prod : p ∣ Nat.choose (n - p - 1) (p - 1) * 2 ^ (n - 2 * p - 1) :=
        ⟨m, hcancel.symm⟩
      have hpdvd_ch : p ∣ Nat.choose (n - p - 1) (p - 1) := by
        rcases hp_prime.dvd_mul.mp hpdvd_prod with hc | hpow
        · exact hc
        · have hp2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow hpow
          have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hp2
          omega
      have hpdvd_df : p ∣ (n - p - 1).descFactorial (p - 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact dvd_mul_of_dvd_right hpdvd_ch _
      rw [Nat.descFactorial_eq_prod_range] at hpdvd_df
      obtain ⟨i, hi_mem, hi_dvd⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hpdvd_df
      have hi_lt : i < p - 1 := Finset.mem_range.mp hi_mem
      have hsum : ((n - p - 1) - i + p) + (i + 1) = n := by omega
      have hpdvd_left : p ∣ (n - p - 1) - i + p := dvd_add hi_dvd (dvd_refl p)
      have hpdvd_i1 : p ∣ i + 1 := (Nat.dvd_add_right hpdvd_left).mp (hsum.symm ▸ hp_dvd)
      have hle : p ≤ i + 1 := Nat.le_of_dvd (by omega) hpdvd_i1
      omega
