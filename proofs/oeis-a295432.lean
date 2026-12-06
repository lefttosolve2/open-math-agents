import OMAStatements.S_oeis_a295432
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

namespace OMA.P_oeis_a295432
open OMA.S_oeis_a295432

private lemma ol (n q : ℕ) (hn : 0 < n) (hq : 1 < q) :
    (if q ∣ 6 * n + 1 then 1 else 0) + (if q ∣ 12 * n - 1 then 1 else 0) +
      (6 * n / q + 6 * n / q + 4 * n / q + n / q) ≤ 12 * n / q + 3 * n / q + 2 * n / q := by
  have tab (t : ℕ) : 2 * (t / 2) + t / 3 + t / 12 +
      (if t % 12 = 1 ∨ t % 12 = 5 ∨ t % 12 = 7 ∨ t % 12 = 8 ∨ t % 12 = 9 ∨ t % 12 = 11 then 1 else 0) =
      t + t / 4 + t / 6 := by
    obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 12 ∧ t = b + 12 * a := ⟨t / 12, t % 12, Nat.mod_lt _ (by decide), (Nat.mod_add_div t 12).symm⟩
    interval_cases b <;> simp [Nat.add_mul_div_left, Nat.add_mul_mod_self_left] <;> omega
  have fs (c k : ℕ) (hc : 0 < c) (hck : c * k = 12) : 12 * n / q / c = k * n / q := by
    rw [← hck, Nat.mul_assoc, Nat.div_div_eq_div_mul, Nat.mul_comm q c, Nat.mul_div_mul_left _ _ hc]
  have h := tab (12 * n / q)
  rw [fs 2 6 (by decide) (by decide), fs 3 4 (by decide) (by decide), fs 12 1 (by decide) (by decide),
    fs 4 3 (by decide) (by decide), fs 6 2 (by decide) (by decide), one_mul] at h
  have qd {a : ℕ} (ha : 0 < a) (hb : a * q ≤ 12 * n) (hc : 12 * n < (a + 1) * q) : 12 * n / q = a :=
    le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 hc)) ((Nat.le_div_iff_mul_le (by omega)).2 hb)
  by_cases h1 : q ∣ 6 * n + 1
  · have h2 : ¬ q ∣ 12 * n - 1 := fun h2 => by
      have := Nat.le_of_dvd (by decide : 0 < 3) (show q ∣ 3 from (show 3 = 2 * (6 * n + 1) - (12 * n - 1) by omega) ▸
        Nat.dvd_sub (dvd_mul_of_dvd_right h1 2) h2)
      interval_cases q <;> omega
    obtain ⟨k, hk⟩ := h1; cases k with | zero => simp at hk | succ k =>
      have dk : k + 1 ∣ 6 * n + 1 := ⟨q, by simpa [Nat.mul_comm] using hk⟩
      have h2' : ¬ 2 ∣ k + 1 := fun hd => (by omega : ¬ 2 ∣ 6 * n + 1) (hd.trans dk)
      have h3' : ¬ 3 ∣ k + 1 := fun hd => (by omega : ¬ 3 ∣ 6 * n + 1) (hd.trans dk)
      have ht : 12 * n / q = 2 * k + 1 := qd (by omega) (by nlinarith) (by nlinarith)
      have r : (12 * n / q) % 12 = 1 ∨ (12 * n / q) % 12 = 9 := by rw [ht]; omega
      have h1' : q ∣ 6 * n + 1 := ⟨k + 1, hk⟩
      split_ifs
      split at h <;> first | omega | tauto
  · by_cases h2 : q ∣ 12 * n - 1
    · obtain ⟨k, hk⟩ := h2
      have dk : k ∣ 12 * n - 1 := ⟨q, by simpa [Nat.mul_comm] using hk⟩
      have h2' : ¬ 2 ∣ k := fun hd => (by omega : ¬ 2 ∣ 12 * n - 1) (hd.trans dk)
      have h3' : ¬ 3 ∣ k := fun hd => (by omega : ¬ 3 ∣ 12 * n - 1) (hd.trans dk)
      have he : 12 * n = q * k + 1 := by omega
      have ht : 12 * n / q = k := qd (by omega) (by nlinarith) (by nlinarith)
      have r : (12 * n / q) % 12 = 1 ∨ (12 * n / q) % 12 = 5 ∨ (12 * n / q) % 12 = 7 ∨ (12 * n / q) % 12 = 11 := by
        rw [ht]; omega
      have h2'' : q ∣ 12 * n - 1 := ⟨k, hk⟩
      split_ifs
      split at h <;> first | omega | tauto
    · simp only [if_neg h1, if_neg h2]; split at h <;> omega

private lemma sol : type_of% @main := by
  intro n hn
  have pf : 0 < 12 * n - 1 := by omega
  refine (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).1 fun p => ?_
  by_cases hp : p.Prime
  · have sf m (hm : 0 < m) : (p - 1) * m.factorial.factorization p < m := by
      have := Nat.sub_one_mul_factorization_factorial (n := m) hp
      have := Nat.getLast_digit_ne_zero p hm.ne'
      have := List.le_sum_of_mem (List.getLast_mem (l := p.digits m) (Nat.digits_ne_nil_iff_ne_zero.2 hm.ne'))
      omega
    simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply]
    by_cases h2 : p = 2
    · subst p
      rw [show (6 : ℕ).factorization 2 = 1 by rw [show (6 : ℕ) = 2 * 3 by decide,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, Nat.prime_two.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)],
        Nat.factorization_eq_zero_of_not_dvd (by omega), Nat.factorization_eq_zero_of_not_dvd (by omega)]
      have h12 := Nat.factorization_factorial_mul (n := 6 * n) Nat.prime_two
      have h6 := Nat.factorization_factorial_mul (n := 3 * n) Nat.prime_two
      have h4 := Nat.factorization_factorial_mul (n := 2 * n) Nat.prime_two
      have h := sf n hn; norm_num [← Nat.mul_assoc] at h12 h6 h4 h; omega
    by_cases h3 : p = 3
    · subst p
      rw [show (6 : ℕ).factorization 3 = 1 by rw [show (6 : ℕ) = 2 * 3 by decide,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, Nat.prime_three.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)],
        Nat.factorization_eq_zero_of_not_dvd (by omega), Nat.factorization_eq_zero_of_not_dvd (by omega)]
      have h12 := Nat.factorization_factorial_mul (n := 4 * n) Nat.prime_three
      have h6 := Nat.factorization_factorial_mul (n := 2 * n) Nat.prime_three
      have h3' := Nat.factorization_factorial_mul (n := n) Nat.prime_three
      have h := sf (2 * n) (by omega); norm_num [← Nat.mul_assoc] at h12 h6 h3' h; omega
    have h6 : ¬ p ∣ 6 := by
      rw [show 6 = 2 * 3 by decide, hp.dvd_mul]
      simpa [Nat.prime_dvd_prime_iff_eq hp Nat.prime_two, Nat.prime_dvd_prime_iff_eq hp Nat.prime_three] using
        (by tauto : ¬ (p = 2 ∨ p = 3))
    rw [Nat.factorization_eq_zero_of_not_dvd h6, zero_add]
    let b := 12 * n + 2
    have bd k (hk : k ≤ 12 * n + 1) : Nat.log p k < b := (Nat.log_le_self p k).trans_lt (by dsimp [b]; omega)
    have val k (hk : 0 < k) (hle : k ≤ 12 * n + 1) : k.factorization p = ∑ i ∈ Finset.Ico 1 b, if p ^ i ∣ k then 1 else 0 := by
      rw [Nat.factorization_eq_card_pow_dvd_of_lt hp hk (Nat.lt_pow_of_log_lt hp.one_lt (bd k hle))]; simp [Finset.sum_boole]
    rw [val (6 * n + 1) (by omega) (by omega), val (12 * n - 1) (by omega) (by omega)]
    simp only [Nat.factorization_factorial hp (bd (6 * n) (by omega)), Nat.factorization_factorial hp (bd (4 * n) (by omega)),
      Nat.factorization_factorial hp (bd n (by omega)), Nat.factorization_factorial hp (bd (12 * n) (by omega)),
      Nat.factorization_factorial hp (bd (3 * n) (by omega)), Nat.factorization_factorial hp (bd (2 * n) (by omega)), ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => ol n (p ^ i) hn (one_lt_pow₀ hp.one_lt (by have := (Finset.mem_Ico.1 hi).1; omega))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OMA.P_oeis_a295432

theorem OMA.solution : type_of% @OMA.S_oeis_a295432.main := OMA.P_oeis_a295432.sol
