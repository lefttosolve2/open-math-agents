import OMAStatements.S_oeis_a231692
import Mathlib

namespace OMA.S_oeis_a231692

private lemma two_pow_dvd_le {w v o : ℕ} (ho : ¬ 2 ∣ o) (h : 2 ^ w ∣ 2 ^ v * o) : w ≤ v := by
  have hc : Nat.Coprime (2 ^ w) o :=
    Nat.Coprime.pow_left w ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ho)
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (hc.dvd_of_dvd_mul_right h)

private lemma norm_two_pow (w : ℕ) : padicNorm 2 ((2 : ℚ) ^ w) = ((2 : ℚ)⁻¹) ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ, padicNorm.mul, ih, pow_succ]
    congr 1
    simpa using padicNorm.padicNorm_p_of_prime (p := 2)

private lemma norm_unit {N w o : ℕ} (ho : ¬ 2 ∣ o) (hN : N = 2 ^ w * o) {d : ℚ}
    (hd : d = 1 / (N : ℚ) ∨ d = -(1 / (N : ℚ))) : padicNorm 2 d = (2 : ℚ) ^ w := by
  have h1 : padicNorm 2 (1 / (N : ℚ)) = (2 : ℚ) ^ w := by
    rw [padicNorm.div, padicNorm.one, hN]
    push_cast
    rw [padicNorm.mul, (padicNorm.nat_eq_one_iff o).2 ho, mul_one, norm_two_pow]
    simp
  rcases hd with rfl | rfl
  · exact h1
  · rw [padicNorm.neg]; exact h1

private lemma f_succ (n : ℕ) :
    f (n + 1) - f n = 1 / ((n + 1 : ℕ) : ℚ) ∨ f (n + 1) - f n = -(1 / ((n + 1 : ℕ) : ℚ)) := by
  simp only [f, step]
  split_ifs
  · right; ring
  · left; ring

private lemma key (m n : ℕ) (hmn : m + 1 ≤ n) :
    ∃ w o : ℕ, ¬ 2 ∣ o ∧ m < 2 ^ w * o ∧ 2 ^ w * o ≤ n ∧
      (∀ j, m < j → j ≤ n → 2 ^ w ∣ j → j = 2 ^ w * o) ∧
      padicNorm 2 (f n - f m) = (2 : ℚ) ^ w := by
  induction n, hmn using Nat.le_induction with
  | base =>
    obtain ⟨w, o, hodd, hN⟩ : ∃ w o : ℕ, Odd o ∧ m + 1 = 2 ^ w * o :=
      Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero m)
    have ho : ¬ 2 ∣ o := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.2 hodd
    refine ⟨w, o, ho, by rw [← hN]; omega, by rw [← hN], ?_, ?_⟩
    · intro j h1 h2 _
      rw [← hN]; omega
    · exact norm_unit ho hN (f_succ m)
  | succ n hmn ih =>
    obtain ⟨w, o, ho, h1, h2, huniq, hnorm⟩ := ih
    obtain ⟨v, o', hodd, hN⟩ : ∃ v o' : ℕ, Odd o' ∧ n + 1 = 2 ^ v * o' :=
      Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero n)
    have ho' : ¬ 2 ∣ o' := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.2 hodd
    have hnd : padicNorm 2 (f (n + 1) - f n) = (2 : ℚ) ^ v := norm_unit ho' hN (f_succ n)
    have hsplit : f (n + 1) - f m = (f n - f m) + (f (n + 1) - f n) := by ring
    rcases lt_trichotomy v w with hvw | hvw | hvw
    · refine ⟨w, o, ho, h1, Nat.le_succ_of_le h2, ?_, ?_⟩
      · intro j hj1 hj2 hdvd
        rcases Nat.lt_or_ge j (n + 1) with h | h
        · exact huniq j hj1 (by omega) hdvd
        · have hj : j = n + 1 := by omega
          rw [hj, hN] at hdvd
          exact absurd (two_pow_dvd_le ho' hdvd) (by omega)
      · have hlt : (2 : ℚ) ^ v < 2 ^ w := pow_lt_pow_right₀ (by norm_num) hvw
        rw [hsplit, padicNorm.add_eq_max_of_ne (by rw [hnorm, hnd]; exact hlt.ne'), hnorm, hnd]
        exact max_eq_left hlt.le
    · exfalso
      subst hvw
      have hoo : o < o' := by
        by_contra hcon
        have h3 := Nat.mul_le_mul_left (2 ^ v) (not_lt.1 hcon)
        omega
      have hoo2 : o + 2 ≤ o' := by omega
      have h3 := Nat.mul_le_mul_left (2 ^ v) hoo2
      have hP : 0 < 2 ^ v := by positivity
      have e1 : 2 ^ v * (o + 1) = 2 ^ v * o + 2 ^ v := by ring
      have e2 : 2 ^ v * (o + 2) = 2 ^ v * o + 2 * 2 ^ v := by ring
      have hj := huniq (2 ^ v * (o + 1)) (by omega) (by omega) (Dvd.intro _ rfl)
      omega
    · refine ⟨v, o', ho', by rw [← hN]; omega, by rw [← hN], ?_, ?_⟩
      · intro j hj1 hj2 hdvd
        rcases Nat.lt_or_ge j (n + 1) with h | h
        · exfalso
          have h3 := huniq j hj1 (by omega) (dvd_trans (pow_dvd_pow 2 hvw.le) hdvd)
          rw [h3] at hdvd
          exact absurd (two_pow_dvd_le ho hdvd) (by omega)
        · rw [← hN]; omega
      · have hlt : (2 : ℚ) ^ w < 2 ^ v := pow_lt_pow_right₀ (by norm_num) hvw
        rw [hsplit, padicNorm.add_eq_max_of_ne (by rw [hnorm, hnd]; exact hlt.ne), hnorm, hnd]
        exact max_eq_right hlt.le

end OMA.S_oeis_a231692

open OMA.S_oeis_a231692 in
theorem OMA.solution : type_of% @OMA.S_oeis_a231692.main := by
  have hne : ∀ m n : ℕ, m < n → f m ≠ f n := by
    intro m n hmn h
    obtain ⟨w, o, -, -, -, -, hnorm⟩ := key m n hmn
    rw [h, sub_self, padicNorm.zero] at hnorm
    exact (pow_pos (by norm_num : (0 : ℚ) < 2) w).ne hnorm
  intro x y hxy
  by_contra hxy'
  rcases Nat.lt_or_gt_of_ne hxy' with h | h
  · exact hne x y h hxy
  · exact hne y x h hxy.symm

