import OMAStatements.S_oeis_a259663
import Mathlib

open OMA.S_oeis_a259663

namespace OMA.P_oeis_a259663

lemma v2_eq (y m : ℕ) (hy : y ≠ 0) :
    padicValNat 2 y = m ↔ 2 ^ m ∣ y ∧ ¬ 2 ^ (m + 1) ∣ y := by
  rw [padicValNat_dvd_iff_le hy, padicValNat_dvd_iff_le hy]
  omega

lemma v2_two_mul_odd (A : ℕ) (hA : A % 2 = 1) : padicValNat 2 (2 * A) = 1 := by
  rw [v2_eq _ _ (by omega)]
  norm_num
  omega

lemma red_rise (A : ℕ) (hA : A % 2 = 0) (hA1 : 1 ≤ A) : red (2 * A - 1) = 3 * A - 1 := by
  unfold red
  have e : 3 * (2 * A - 1) + 1 = 2 * (3 * A - 1) := by omega
  rw [e, v2_two_mul_odd _ (by omega), pow_one]
  omega

lemma R_succ (S i : ℕ) : R S (i + 1) = red (R S i) := by
  unfold R
  rw [Function.iterate_succ_apply']

lemma R_formula (K u : ℕ) (hu : 1 ≤ u) :
    ∀ i, i < K → R (2 ^ K * u - 1) i = 3 ^ i * 2 ^ (K - i) * u - 1 := by
  intro i
  induction i with
  | zero => intro _; simp [R]
  | succ i ih =>
    intro hi
    rw [R_succ, ih (by omega)]
    have e1 : K - i = (K - (i + 1)) + 1 := by omega
    have e2 : K - (i + 1) = (K - (i + 2)) + 1 := by omega
    have hY : 3 ^ i * 2 ^ (K - i) * u = 2 * (3 ^ i * 2 ^ (K - (i + 1)) * u) := by
      rw [e1, pow_succ]; ring
    have hev : 3 ^ i * 2 ^ (K - (i + 1)) * u = 2 * (3 ^ i * 2 ^ (K - (i + 2)) * u) := by
      rw [e2, pow_succ]; ring
    have hpos : 0 < 3 ^ i * 2 ^ (K - (i + 1)) * u := by positivity
    rw [hY, red_rise _ (by omega) (by omega)]
    congr 1
    ring

lemma R_rise (K u : ℕ) (hu : 1 ≤ u) (i : ℕ) (hi : i + 1 < K) :
    R (2 ^ K * u - 1) i < R (2 ^ K * u - 1) (i + 1) := by
  rw [R_formula K u hu i (by omega), R_formula K u hu (i + 1) hi]
  have e1 : K - i = (K - (i + 1)) + 1 := by omega
  have hY : 3 ^ i * 2 ^ (K - i) * u = 2 * (3 ^ i * 2 ^ (K - (i + 1)) * u) := by
    rw [e1, pow_succ]; ring
  have hZ : 3 ^ (i + 1) * 2 ^ (K - (i + 1)) * u = 3 * (3 ^ i * 2 ^ (K - (i + 1)) * u) := by
    rw [pow_succ]; ring
  have hpos : 0 < 3 ^ i * 2 ^ (K - (i + 1)) * u := by positivity
  rw [hY, hZ]
  omega

lemma R_last (K u : ℕ) (hK : 1 ≤ K) (hu : 1 ≤ u) :
    R (2 ^ K * u - 1) (K - 1) = 2 * (3 ^ (K - 1) * u) - 1 := by
  rw [R_formula K u hu (K - 1) (by omega)]
  have e : K - (K - 1) = 1 := by omega
  rw [e]
  congr 1
  ring

lemma val_last (K u : ℕ) (hK : 1 ≤ K) (hu : 1 ≤ u) :
    3 * R (2 ^ K * u - 1) (K - 1) + 1 = 2 * (3 * (3 ^ (K - 1) * u) - 1) := by
  rw [R_last K u hK hu]
  have : 0 < 3 ^ (K - 1) * u := by positivity
  omega

lemma R_drop (K u : ℕ) (hK : 1 ≤ K) (hu : u % 2 = 1) (hS : 1 < 2 ^ K * u - 1) :
    R (2 ^ K * u - 1) K < R (2 ^ K * u - 1) (K - 1) := by
  have hstep : R (2 ^ K * u - 1) K = red (R (2 ^ K * u - 1) (K - 1)) := by
    have := R_succ (2 ^ K * u - 1) (K - 1)
    rwa [show K - 1 + 1 = K by omega] at this
  rw [hstep]
  set B := 3 ^ (K - 1) * u with hB
  have hBodd : B % 2 = 1 := by
    rw [hB, Nat.mul_mod, Nat.pow_mod]
    norm_num
    exact hu
  have hB2 : 2 ≤ B := by
    rcases Nat.lt_or_ge K 2 with h | h
    · have : K = 1 := by omega
      subst this
      simp only [Nat.sub_self, pow_zero, one_mul] at hB
      rw [hB]
      simp only [pow_one] at hS
      omega
    · have h3 : 3 ≤ 3 ^ (K - 1) := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 3 ^ (K - 1) ≤ B := by
        rw [hB]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hlast := R_last K u hK (by omega)
  rw [← hB] at hlast
  rw [hlast]
  unfold red
  have e : 3 * (2 * B - 1) + 1 = 2 * (3 * B - 1) := by omega
  rw [e]
  have hv : 2 ≤ padicValNat 2 (2 * (3 * B - 1)) := by
    rw [← padicValNat_dvd_iff_le (by omega)]
    norm_num
    omega
  have h4 : 4 ≤ 2 ^ padicValNat 2 (2 * (3 * B - 1)) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hv
  calc 2 * (3 * B - 1) / 2 ^ padicValNat 2 (2 * (3 * B - 1)) ≤ 2 * (3 * B - 1) / 4 :=
        Nat.div_le_div_left h4 (by norm_num)
    _ < 2 * B - 1 := by omega

lemma char (K u n k : ℕ) (hK : 1 ≤ K) (hu : u % 2 = 1) (hS : 1 < 2 ^ K * u - 1) :
    InClass n k (2 ^ K * u - 1) ↔
      k = K ∧ n = padicValNat 2 (2 * (3 * (3 ^ (K - 1) * u) - 1)) := by
  have hu1 : 1 ≤ u := by omega
  constructor
  · rintro ⟨hk1, hnd, hdk, hn⟩
    have hkK : k = K := by
      rcases lt_trichotomy k K with h | h | h
      · have := R_rise K u hu1 (k - 1) (by omega)
        have e : k - 1 + 1 = k := by omega
        rw [e] at this
        omega
      · exact h
      · have := hnd K hK h
        have := R_drop K u hK hu hS
        omega
    subst hkK
    refine ⟨rfl, ?_⟩
    rw [← hn, val_last k u hK hu1]
  · rintro ⟨rfl, hn⟩
    refine ⟨hK, ?_, R_drop k u hK hu hS, ?_⟩
    · intro i hi1 hik
      have := R_rise k u hu1 (i - 1) (by omega)
      have e : i - 1 + 1 = i := by omega
      rw [e] at this
      omega
    · rw [val_last k u hK hu1, hn]

lemma two_adic_unique (K k u w : ℕ) (hu : u % 2 = 1) (hw : w % 2 = 1)
    (h : 2 ^ K * u = 2 ^ k * w) : K = k ∧ u = w := by
  have hu0 : 0 < u := by omega
  have hw0 : 0 < w := by omega
  have hK : padicValNat 2 (2 ^ K * u) = K := by
    rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega)]
    simp
  have hk : padicValNat 2 (2 ^ k * w) = k := by
    rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega)]
    simp
  have hKk : K = k := by rw [← hK, ← hk, h]
  subst hKk
  refine ⟨rfl, ?_⟩
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

lemma mod_iff (K u k m c : ℕ) (hu : u % 2 = 1) (hc : c % 2 = 1) (hcm : c < 2 ^ m)
    (hm : 1 ≤ m) :
    (2 ^ K * u - 1) % 2 ^ (m + k) = 2 ^ k * c - 1 ↔ k = K ∧ u % 2 ^ m = c := by
  have hu0 : 0 < u := by omega
  have hc0 : 0 < c := by omega
  have hpk : 0 < 2 ^ k := by positivity
  have hpK : 0 < 2 ^ K := by positivity
  have hkc : 1 ≤ 2 ^ k * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hKu : 1 ≤ 2 ^ K * u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hM : 2 ^ (m + k) = 2 ^ k * 2 ^ m := by rw [pow_add]; ring
  have hm2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  constructor
  · intro h
    have hdm := Nat.div_add_mod (2 ^ K * u - 1) (2 ^ (m + k))
    rw [h] at hdm
    set t := (2 ^ K * u - 1) / 2 ^ (m + k)
    have key : 2 ^ K * u = 2 ^ k * (2 ^ m * t + c) := by
      rw [hM] at hdm
      have : 2 ^ k * (2 ^ m * t + c) = 2 ^ k * 2 ^ m * t + 2 ^ k * c := by ring
      omega
    have hw : (2 ^ m * t + c) % 2 = 1 := by
      rw [hm2]
      have : 2 * 2 ^ (m - 1) * t = 2 * (2 ^ (m - 1) * t) := by ring
      omega
    obtain ⟨h1, h2⟩ := two_adic_unique K k u _ hu hw key
    refine ⟨h1.symm, ?_⟩
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hcm]
  · rintro ⟨rfl, h⟩
    have hdu := Nat.div_add_mod u (2 ^ m)
    rw [h] at hdu
    set t := u / 2 ^ m
    have e : 2 ^ k * u - 1 = (2 ^ k * c - 1) + 2 ^ (m + k) * t := by
      rw [hM]
      have : 2 ^ k * u = 2 ^ k * 2 ^ m * t + 2 ^ k * c := by
        rw [← hdu]; ring
      omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    rw [hM]
    have : 2 ^ k * (c + 1) ≤ 2 ^ k * 2 ^ m := Nat.mul_le_mul_left _ (by omega)
    have : 2 ^ k * (c + 1) = 2 ^ k * c + 2 ^ k := by ring
    omega

lemma pow3_mod8 (j : ℕ) : 3 ^ j % 8 = if j % 2 = 1 then 3 else 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs with h1 h2 h2 <;> omega

theorem rows : ∀ k : ℕ, 1 ≤ k → ∀ S : ℕ, Odd S → 1 < S →
    (InClass 2 k S ↔ S % 2 ^ (2 + k) = T2 k) ∧ (InClass 3 k S ↔ S % 2 ^ (3 + k) = T3 k) := by
  intro k hk S hSodd hS
  obtain ⟨K, u, hu, hSu⟩ := Nat.exists_eq_two_pow_mul_odd (show S + 1 ≠ 0 by omega)
  have hu2 : u % 2 = 1 := Nat.odd_iff.mp hu
  have hS2 : S % 2 = 1 := Nat.odd_iff.mp hSodd
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h
      simp at hSu
      omega
    · exact h
  have hSe : S = 2 ^ K * u - 1 := by omega
  rw [hSe] at hS ⊢
  rw [char K u 2 k hK hu2 hS, char K u 3 k hK hu2 hS]
  -- the valuation, in terms of X = 3^(K-1) * u
  set X := 3 ^ (K - 1) * u with hX
  have hu0 : 0 < u := by omega
  have hX1 : 1 ≤ X := Nat.mul_pos (by positivity) hu0
  have hXmod : X % 8 = (3 ^ (K - 1) % 8) * (u % 8) % 8 := by
    rw [hX, Nat.mul_mod]
  have h3 := pow3_mod8 (K - 1)
  have hXu : ((K - 1) % 2 = 1 ∧ X % 8 = 3 * (u % 8) % 8) ∨ ((K - 1) % 2 = 0 ∧ X % 8 = u % 8) := by
    rcases Nat.mod_two_eq_zero_or_one (K - 1) with hp | hp
    · right
      refine ⟨hp, ?_⟩
      rw [hXmod, h3, if_neg (by omega), one_mul, Nat.mod_mod]
    · left
      exact ⟨hp, by rw [hXmod, h3, if_pos hp]⟩
  have hy : 2 * (3 * X - 1) ≠ 0 := by omega
  have hv2 : padicValNat 2 (2 * (3 * X - 1)) = 2 ↔ X % 4 = 1 := by
    rw [v2_eq _ _ hy]
    norm_num
    omega
  have hv3 : padicValNat 2 (2 * (3 * X - 1)) = 3 ↔ X % 8 = 7 := by
    rw [v2_eq _ _ hy]
    norm_num
    omega
  have hT2 : T2 k = 2 ^ k * (if k % 2 = 1 then 1 else 3) - 1 := by
    unfold T2; split_ifs <;> ring_nf
  have hT3 : T3 k = 2 ^ k * (if k % 2 = 1 then 7 else 5) - 1 := by
    unfold T3; split_ifs <;> ring_nf
  have e4 : (2 : ℕ) ^ 2 = 4 := by norm_num
  have e8 : (2 : ℕ) ^ 3 = 8 := by norm_num
  constructor
  · rw [hT2, mod_iff K u k 2 _ hu2 (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      (by norm_num), e4]
    constructor
    · rintro ⟨hkK, hv⟩
      refine ⟨hkK, ?_⟩
      have := hv2.mp hv.symm
      split_ifs <;> rcases hXu with ⟨hp, hx⟩ | ⟨hp, hx⟩ <;> omega
    · rintro ⟨hkK, hv⟩
      refine ⟨hkK, (hv2.mpr ?_).symm⟩
      split_ifs at hv <;> rcases hXu with ⟨hp, hx⟩ | ⟨hp, hx⟩ <;> omega
  · rw [hT3, mod_iff K u k 3 _ hu2 (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      (by norm_num), e8]
    constructor
    · rintro ⟨hkK, hv⟩
      refine ⟨hkK, ?_⟩
      have := hv3.mp hv.symm
      split_ifs <;> rcases hXu with ⟨hp, hx⟩ | ⟨hp, hx⟩ <;> omega
    · rintro ⟨hkK, hv⟩
      refine ⟨hkK, (hv3.mpr ?_).symm⟩
      split_ifs at hv <;> rcases hXu with ⟨hp, hx⟩ | ⟨hp, hx⟩ <;> omega

end OMA.P_oeis_a259663

theorem OMA.solution : type_of% @OMA.S_oeis_a259663.main := by
  exact OMA.P_oeis_a259663.rows
