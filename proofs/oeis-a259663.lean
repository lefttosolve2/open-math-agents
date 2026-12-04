import OMAStatements.S_oeis_a259663
import Mathlib

namespace OMA.X_oeis_a259663

open OMA.S_oeis_a259663

lemma v2_mul_odd (m c : ℕ) (hc : Odd c) : padicValNat 2 (2 ^ m * c) = m := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hnd : ¬ 2 ∣ c := by
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hc
  rw [padicValNat.mul (by positivity) hc0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd, add_zero]

lemma uniq {m k c d : ℕ} (hc : Odd c) (hd : Odd d) (h : 2 ^ m * c = 2 ^ k * d) :
    m = k ∧ c = d := by
  have hmk : m = k := by
    have := congrArg (padicValNat 2) h
    rwa [v2_mul_odd m c hc, v2_mul_odd k d hd] at this
  subst hmk
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

lemma red_eq (x v y : ℕ) (hy : Odd y) (h : 3 * x + 1 = 2 ^ v * y) : red x = y := by
  unfold red
  rw [h, v2_mul_odd v y hy]
  exact Nat.mul_div_cancel_left y (by positivity)

lemma stepA (j c : ℕ) (hc : Odd c) :
    red (2 ^ (j + 2) * c - 1) = 2 ^ (j + 1) * (3 * c) - 1 := by
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ (j + 1) * c = 2 * M ∧ 1 ≤ M := by
    refine ⟨2 ^ j * c, by ring, ?_⟩
    have : 0 < c := hc.pos
    have : 0 < 2 ^ j := by positivity
    nlinarith
  have e1 : 2 ^ (j + 2) * c = 4 * M := by rw [pow_succ]; linarith [hM.1, show 2 ^ (j+1) * 2 * c = 2 * (2 ^ (j+1) * c) by ring]
  have e2 : 2 ^ (j + 1) * (3 * c) = 6 * M := by linarith [hM.1, show 2 ^ (j+1) * (3 * c) = 3 * (2 ^ (j+1) * c) by ring]
  rw [e1, e2]
  apply red_eq _ 1
  · exact ⟨3 * M - 1, by omega⟩
  · rw [pow_one]; omega

lemma odd_pow3_mul (j c : ℕ) (hc : Odd c) : Odd (3 ^ j * c) :=
  (Odd.pow (by decide : Odd 3)).mul hc

lemma stepB (m c : ℕ) (hc : Odd c) :
    ∀ j, j + 1 ≤ m → R (2 ^ m * c - 1) j = 2 ^ (m - j) * (3 ^ j * c) - 1 := by
  intro j
  induction j with
  | zero => intro _; simp [R]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have hRs : R (2 ^ m * c - 1) (j + 1) = red (R (2 ^ m * c - 1) j) := by
      simp only [R]; rw [Function.iterate_succ_apply']
    rw [hRs, h1]
    have hm : m - j = (m - j - 2) + 2 := by omega
    rw [hm, stepA _ _ (odd_pow3_mul j c hc)]
    have hm2 : m - j - 2 + 1 = m - (j + 1) := by omega
    rw [hm2, pow_succ]
    ring_nf

lemma pow3_mod4 (k : ℕ) : 3 ^ k % 4 = if k % 2 = 1 then 3 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs with h1 h2 h2 <;> omega

lemma pow3_mod8 (k : ℕ) : 3 ^ k % 8 = if k % 2 = 1 then 3 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs with h1 h2 h2 <;> omega

lemma v_one_iff (y : ℕ) (hy : y ≠ 0) : padicValNat 2 y = 1 ↔ y % 4 = 2 := by
  have h1 := @padicValNat_dvd_iff_le 2 _ y 1 hy
  have h2 := @padicValNat_dvd_iff_le 2 _ y 2 hy
  rw [Nat.dvd_iff_mod_eq_zero] at h1 h2
  norm_num at h1 h2
  constructor
  · intro h
    have a1 : y % 2 = 0 := h1.2 (by omega)
    have a2 : ¬ y % 4 = 0 := fun h' => by have := h2.1 h'; omega
    omega
  · intro h
    have a1 : 1 ≤ padicValNat 2 y := h1.1 (by omega)
    have a2 : ¬ 2 ≤ padicValNat 2 y := fun h' => by have := h2.2 h'; omega
    omega

lemma v_two_iff (y : ℕ) (hy : y ≠ 0) : padicValNat 2 y = 2 ↔ y % 8 = 4 := by
  have h2 := @padicValNat_dvd_iff_le 2 _ y 2 hy
  have h3 := @padicValNat_dvd_iff_le 2 _ y 3 hy
  rw [Nat.dvd_iff_mod_eq_zero] at h2 h3
  norm_num at h2 h3
  constructor
  · intro h
    have a1 : y % 4 = 0 := h2.2 (by omega)
    have a2 : ¬ y % 8 = 0 := fun h' => by have := h3.1 h'; omega
    omega
  · intro h
    have a1 : 2 ≤ padicValNat 2 y := h2.1 (by omega)
    have a2 : ¬ 3 ≤ padicValNat 2 y := fun h' => by have := h3.2 h'; omega
    omega

lemma modlem (m c k e t : ℕ) (hc : Odd c) (he : 1 ≤ e) (ht : Odd t) (hte : t < 2 ^ e) :
    (2 ^ m * c - 1) % 2 ^ (e + k) = 2 ^ k * t - 1 ↔ m = k ∧ c % 2 ^ e = t := by
  have hpc : 1 ≤ 2 ^ m * c := Nat.mul_pos (by positivity) hc.pos
  have htp : 1 ≤ 2 ^ k * t := Nat.mul_pos (by positivity) ht.pos
  have hlt : 2 ^ k * t < 2 ^ (e + k) := by
    calc 2 ^ k * t < 2 ^ k * 2 ^ e := (Nat.mul_lt_mul_left (by positivity)).2 hte
      _ = 2 ^ (e + k) := by rw [pow_add, mul_comm]
  constructor
  · intro h
    have hd := Nat.div_add_mod (2 ^ m * c - 1) (2 ^ (e + k))
    rw [h] at hd
    set q := (2 ^ m * c - 1) / 2 ^ (e + k)
    have h2 : 2 ^ m * c = 2 ^ k * (2 ^ e * q + t) := by
      have : 2 ^ (e + k) * q = 2 ^ k * (2 ^ e * q) := by rw [pow_add]; ring
      rw [mul_add, ← this]; omega
    have hodd : Odd (2 ^ e * q + t) := by
      have : Even (2 ^ e * q) := (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right q
      exact this.add_odd ht
    obtain ⟨rfl, hc'⟩ := uniq hc hodd h2
    refine ⟨rfl, ?_⟩
    rw [hc', Nat.mul_add_mod, Nat.mod_eq_of_lt hte]
  · rintro ⟨rfl, hct⟩
    have hd := Nat.div_add_mod c (2 ^ e)
    rw [hct] at hd
    have e1 : 2 ^ m * c = 2 ^ (e + m) * (c / 2 ^ e) + 2 ^ m * t := by
      conv_lhs => rw [← hd]
      rw [pow_add]; ring
    have : 2 ^ m * c - 1 = (2 ^ m * t - 1) + 2 ^ (e + m) * (c / 2 ^ e) := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma inclass (n k m c : ℕ) (hc : Odd c) (hm : 1 ≤ m) (hS : 1 < 2 ^ m * c - 1) :
    InClass n k (2 ^ m * c - 1) ↔ k = m ∧ padicValNat 2 (3 ^ m * c - 1) + 1 = n := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set S := 2 ^ (m' + 1) * c - 1 with hSdef
  have hR := stepB (m' + 1) c hc
  have hc1 : 1 ≤ c := hc.pos
  have hmono : ∀ i, 1 ≤ i → i < m' + 1 → R S (i - 1) < R S i := by
    intro i h1 h2
    rw [hR (i - 1) (by omega), hR i (by omega)]
    have p : 0 < 2 ^ (m' + 1 - i) * 3 ^ (i - 1) * c := by positivity
    have a1 : 2 ^ (m' + 1 - (i - 1)) * (3 ^ (i - 1) * c) = 2 * (2 ^ (m' + 1 - i) * 3 ^ (i - 1) * c) := by
      rw [show m' + 1 - (i - 1) = (m' + 1 - i) + 1 by omega, pow_succ]; ring
    have a2 : 2 ^ (m' + 1 - i) * (3 ^ i * c) = 3 * (2 ^ (m' + 1 - i) * 3 ^ (i - 1) * c) := by
      rw [show i = (i - 1) + 1 by omega, pow_succ]; simp only [Nat.add_sub_cancel]; ring
    rw [a1, a2]; omega
  set X' := 3 ^ m' * c with hX'
  have hX : 3 ^ (m' + 1) * c = 3 * X' := by rw [hX', pow_succ]; ring
  have hX'2 : 2 ≤ X' := by
    have : 2 ^ m' ≤ 3 ^ m' := Nat.pow_le_pow_left (by norm_num) m'
    have h2 : 2 ^ (m' + 1) * c = 2 * (2 ^ m' * c) := by rw [pow_succ]; ring
    have : 2 ^ m' * c ≤ X' := Nat.mul_le_mul_right c this
    omega
  have hP : R S m' = 2 * X' - 1 := by
    rw [hR m' (by omega), show m' + 1 - m' = 1 by omega, pow_one]
  have hRm : R S (m' + 1) = red (R S m') := by
    simp only [R]; rw [Function.iterate_succ_apply']
  have h3P : 3 * R S m' + 1 = 2 * (3 * X' - 1) := by rw [hP]; omega
  have hne : 3 * X' - 1 ≠ 0 := by omega
  have hv : padicValNat 2 (3 * R S m' + 1) = padicValNat 2 (3 * X' - 1) + 1 := by
    rw [h3P, padicValNat.mul (by norm_num) hne]; simp; ring
  have hv1 : 1 ≤ padicValNat 2 (3 * X' - 1) := by
    have := (@padicValNat_dvd_iff_le 2 _ (3 * X' - 1) 1 hne).1
    apply this
    rw [pow_one, Nat.dvd_iff_mod_eq_zero]
    have : X' % 2 = 1 := by
      have : Odd X' := odd_pow3_mul m' c hc
      exact Nat.odd_iff.1 this
    omega
  have hdrop : R S (m' + 1) < R S m' := by
    rw [hRm]
    unfold red
    have h4 : 4 ≤ 2 ^ padicValNat 2 (3 * R S m' + 1) := by
      rw [hv]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (3 * R S m' + 1) / 2 ^ padicValNat 2 (3 * R S m' + 1) ≤ (3 * R S m' + 1) / 4 :=
          Nat.div_le_div_left h4 (by norm_num)
      _ < R S m' := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [hP]; omega
  rw [hX]
  constructor
  · rintro ⟨hk1, hle, hlt, hn⟩
    have hkm : k = m' + 1 := by
      rcases lt_trichotomy k (m' + 1) with h | h | h
      · have := hmono k hk1 h; omega
      · exact h
      · have := hle (m' + 1) (by omega) h
        simp only [Nat.add_sub_cancel] at this
        omega
    subst hkm
    refine ⟨rfl, ?_⟩
    simp only [Nat.add_sub_cancel] at hn
    rw [hv] at hn; exact hn
  · rintro ⟨rfl, hn⟩
    refine ⟨by omega, fun i h1 h2 => (hmono i h1 h2).le, ?_, ?_⟩
    · simp only [Nat.add_sub_cancel]; exact hdrop
    · simp only [Nat.add_sub_cancel]; rw [hv]; exact hn

end OMA.X_oeis_a259663

open OMA.S_oeis_a259663 OMA.X_oeis_a259663 in
theorem OMA.solution : type_of% @OMA.S_oeis_a259663.main := by
  intro k hk S hSo hS1
  obtain ⟨m, c, hc, hSc⟩ := Nat.exists_eq_two_pow_mul_odd (n := S + 1) (by omega)
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      rw [pow_zero, one_mul] at hSc
      have h1 := Nat.odd_iff.1 hSo
      have h2 := Nat.odd_iff.1 hc
      omega
    · exact h
  have hSe : S = 2 ^ m * c - 1 := by omega
  have hS' : 1 < 2 ^ m * c - 1 := by omega
  have hcm := Nat.odd_iff.1 hc
  rw [hSe]
  have hX3 : 3 ≤ 3 ^ m * c := by
    have : 3 ≤ 3 ^ m := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    exact le_trans this (Nat.le_mul_of_pos_right _ hc.pos)
  have hne : 3 ^ m * c - 1 ≠ 0 := by omega
  have h4 := Nat.mul_mod (3 ^ m) c 4
  have h8 := Nat.mul_mod (3 ^ m) c 8
  rw [pow3_mod4] at h4
  rw [pow3_mod8] at h8
  have v1 := v_one_iff _ hne
  have v2 := v_two_iff _ hne
  by_cases hk2 : k % 2 = 1
  · simp only [T2, T3, hk2, if_true]
    rw [show 2 ^ k - 1 = 2 ^ k * 1 - 1 by rw [mul_one], mul_comm 7]
    rw [inclass _ _ _ _ hc hm hS', inclass _ _ _ _ hc hm hS',
      modlem m c k 2 1 hc (by norm_num) (by decide) (by norm_num),
      modlem m c k 3 7 hc (by norm_num) (by decide) (by norm_num)]
    constructor <;> constructor
    · rintro ⟨rfl, h⟩; refine ⟨rfl, ?_⟩; simp only [hk2, if_true] at h4; have := v1.1 (by omega); omega
    · rintro ⟨rfl, h⟩; refine ⟨rfl, ?_⟩; simp only [hk2, if_true] at h4; have := v1.2 (by omega); omega
    · rintro ⟨rfl, h⟩; refine ⟨rfl, ?_⟩; simp only [hk2, if_true] at h8; have := v2.1 (by omega); omega
    · rintro ⟨rfl, h⟩; refine ⟨rfl, ?_⟩; simp only [hk2, if_true] at h8; have := v2.2 (by omega); omega
  · simp only [T2, T3, hk2, if_false]
    rw [mul_comm 3, mul_comm 5]
    rw [inclass _ _ _ _ hc hm hS', inclass _ _ _ _ hc hm hS',
      modlem m c k 2 3 hc (by norm_num) (by decide) (by norm_num),
      modlem m c k 3 5 hc (by norm_num) (by decide) (by norm_num)]
    constructor <;> constructor
    · rintro ⟨rfl, h⟩; refine ⟨rfl, ?_⟩; simp only [hk2, if_false] at h4; have := v1.1 (by omega); omega
    · rintro ⟨rfl, h⟩; refine ⟨rfl, ?_⟩; simp only [hk2, if_false] at h4; have := v1.2 (by omega); omega
    · rintro ⟨rfl, h⟩; refine ⟨rfl, ?_⟩; simp only [hk2, if_false] at h8; have := v2.1 (by omega); omega
    · rintro ⟨rfl, h⟩; refine ⟨rfl, ?_⟩; simp only [hk2, if_false] at h8; have := v2.2 (by omega); omega
