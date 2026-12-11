import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1

namespace SelfridgeR1H2R1H2R1H1

private lemma dvd_sub_one_of_modEq {a m : ℕ} (ha : 1 ≤ a) (hm : 2 ≤ m) (h : a ≡ 1 [MOD m]) :
    m ∣ a - 1 := by
  change a % m = 1 % m at h
  rw [Nat.mod_eq_of_lt (by omega : 1 < m)] at h
  have hd := Nat.div_add_mod a m
  refine ⟨a / m, ?_⟩
  omega

private lemma two_pow_two_mul_sub_one (k : ℕ) :
    2 ^ (2 * k) - 1 = (2 ^ k - 1) * (2 ^ k + 1) := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hsq : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ k = m + 1 := ⟨2 ^ k - 1, by omega⟩
  rw [hsq, hm, Nat.add_sub_cancel]
  have hmul : (m + 1) * (m + 1) = m * (m + 1 + 1) + 1 := by ring
  rw [hmul, Nat.add_sub_cancel]

private lemma prime_sq_dvd_mul_split {p a b : ℕ} (hp : p.Prime)
    (hnot : ¬ (p ∣ a ∧ p ∣ b)) (hdvd : p ^ 2 ∣ a * b) :
    p ^ 2 ∣ a ∨ p ^ 2 ∣ b := by
  have hp_dvd : p ∣ a * b := dvd_trans ⟨p, sq p⟩ hdvd
  rcases hp.dvd_mul.mp hp_dvd with ha | hb
  · left
    have hnb : ¬ p ∣ b := fun hb => hnot ⟨ha, hb⟩
    have hcop1 : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hnb
    have hcop2 : Nat.Coprime (p ^ 2) b := by
      rw [sq]
      exact hcop1.mul_left hcop1
    exact hcop2.dvd_of_dvd_mul_right hdvd
  · right
    have hna : ¬ p ∣ a := fun ha => hnot ⟨ha, hb⟩
    have hcop1 : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr hna
    have hcop2 : Nat.Coprime (p ^ 2) a := by
      rw [sq]
      exact hcop1.mul_left hcop1
    exact hcop2.dvd_of_dvd_mul_left hdvd

private lemma fib_add_succ (m n : ℕ) :
    (m + n + 1).fib = m.fib * n.fib + (m + 1).fib * (n + 1).fib ∧
    (m + n + 2).fib = m.fib * (n + 1).fib + (m + 1).fib * (n + 2).fib := by
  induction n with
  | zero =>
    constructor
    · simp [Nat.fib_zero, Nat.fib_one]
    · rw [Nat.add_zero, Nat.fib_add_two]
      simp only [zero_add, Nat.fib_one, Nat.fib_two, mul_one]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h1 : m + (n + 1) + 2 = (m + n + 1) + 2 := by omega
    rw [h1, Nat.fib_add_two, ih.1]
    have h2 : m + n + 1 + 1 = m + n + 2 := by omega
    rw [h2, ih.2]
    have ha1 : n + 1 + 1 = n + 2 := by omega
    have ha2 : n + 1 + 2 = (n + 1) + 2 := by omega
    have hf3 : ((n + 1) + 2).fib = (n + 1).fib + (n + 2).fib := Nat.fib_add_two
    have hf2 : (n + 2).fib = n.fib + (n + 1).fib := Nat.fib_add_two
    rw [ha1, ha2, hf3, hf2]
    ring

private lemma fib_two_mul_succ (j : ℕ) :
    (2 * (j + 1)).fib = (j + 1).fib * (j.fib + (j + 2).fib) := by
  have h := (fib_add_succ j (j + 1)).1
  have hidx : j + (j + 1) + 1 = 2 * (j + 1) := by omega
  rw [hidx] at h
  rw [h]
  ring

private lemma not_dvd_fib_consecutive {p : ℕ} (hp : 2 ≤ p) :
    ∀ j : ℕ, ¬ (p ∣ j.fib ∧ p ∣ (j + 1).fib) := by
  intro j
  induction j with
  | zero =>
    rintro ⟨_, h1⟩
    rw [Nat.fib_one] at h1
    have := Nat.le_of_dvd (by decide) h1
    omega
  | succ j ih =>
    rintro ⟨h1, h2⟩
    apply ih
    refine ⟨?_, h1⟩
    rw [Nat.fib_add_two] at h2
    rcases h1 with ⟨u, hu⟩
    rcases h2 with ⟨v, hv⟩
    refine ⟨v - u, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega

private lemma not_dvd_fib_and_lucas {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    ¬ (p ∣ (j + 1).fib ∧ p ∣ j.fib + (j + 2).fib) := by
  rintro ⟨h1, h2⟩
  have h2j : p ∣ 2 * j.fib := by
    rw [Nat.fib_add_two] at h2
    rcases h1 with ⟨u, hu⟩
    rcases h2 with ⟨v, hv⟩
    refine ⟨v - u, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have hj : p ∣ j.fib := by
    rcases hp.dvd_mul.mp h2j with hdiv2 | hj
    · exfalso
      have := Nat.le_of_dvd (by decide) hdiv2
      have := hp.two_le
      omega
    · exact hj
  exact not_dvd_fib_consecutive hp.two_le j ⟨hj, h1⟩

private lemma selfridge_split : OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro hhalf p hp hp2 hp5 hw
  have hp3 : p ≠ 3 := by
    intro h3
    subst h3
    revert hw
    decide
  have hp_odd : p % 2 = 1 := by
    by_contra hne
    have h2 : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | h2' <;> omega
  have hp7 : 7 ≤ p := by
    have := hp.two_le
    omega
  set r := (p - 3) / 2
  have hr2 : 2 ≤ r := by omega
  have hp_eq : p = 2 * r + 3 := by omega
  have hp_r : (2 * r + 3).Prime := hp_eq ▸ hp
  have hw_dvd : p ^ 2 ∣ 2 ^ (2 * (r + 1)) - 1 := by
    have hpm1 : p - 1 = 2 * (r + 1) := by omega
    rw [← hpm1]
    exact dvd_sub_one_of_modEq Nat.one_le_two_pow (by rw [sq]; nlinarith) hw
  rw [two_pow_two_mul_sub_one (r + 1)] at hw_dvd
  have hnot_w : ¬ (p ∣ 2 ^ (r + 1) - 1 ∧ p ∣ 2 ^ (r + 1) + 1) := by
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have hpos : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
    have hd2 : p ∣ 2 := by
      refine ⟨v - u, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have := Nat.le_of_dvd (by decide) hd2
    omega
  have hw_split : (2 * r + 3) ^ 2 ∣ 2 ^ (r + 1) - 1 ∨ (2 * r + 3) ^ 2 ∣ 2 ^ (r + 1) + 1 := by
    rw [← hp_eq]
    exact prime_sq_dvd_mul_split hp hnot_w hw_dvd
  obtain ⟨hA, hB, hC, hD⟩ := hhalf r hr2 hp_r hw_split
  rw [← hp_eq] at hA hB hC hD
  rintro (hminus | hplus)
  · have hpm1 : p - 1 = 2 * (r + 1) := by omega
    rw [hpm1, fib_two_mul_succ r] at hminus
    rcases prime_sq_dvd_mul_split hp (not_dvd_fib_and_lucas hp hp2 r) hminus with h1 | h2
    · exact hA h1
    · exact hB h2
  · have hpp1 : p + 1 = 2 * ((r + 1) + 1) := by omega
    rw [hpp1, fib_two_mul_succ (r + 1)] at hplus
    rcases prime_sq_dvd_mul_split hp (not_dvd_fib_and_lucas hp hp2 (r + 1)) hplus with h1 | h2
    · exact hC (by simpa only [show r + 1 + 1 = r + 2 by omega] using h1)
    · exact hD (by simpa only [show r + 1 + 2 = r + 3 by omega] using h2)

end SelfridgeR1H2R1H2R1H1

theorem OMA.solution : OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1.H1 :=
  SelfridgeR1H2R1H2R1H1.selfridge_split
