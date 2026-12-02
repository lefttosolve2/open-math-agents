import OMAStatements.S_oeis_a241922
import Mathlib

open OMA.S_oeis_a241922

theorem OMA.sqsub (m k : ℕ) (h : k ≤ m) : m ^ 2 - k ^ 2 = (m - k) * (m + k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  apply Nat.sub_eq_of_eq_add
  ring

theorem OMA.key (m : ℕ) : a (m ^ 2) ≠ 2 ↔
    ∃ k, k < m ^ 2 ∧ ArithmeticFunction.cardFactors (m ^ 2 - k ^ 2) = 2 := by
  unfold a
  split_ifs with h
  · refine ⟨fun _ => h, fun _ => ?_⟩
    intro e
    rcases Nat.lt_or_ge (Nat.find h) 2 with h2 | h2
    · interval_cases (Nat.find h) <;> simp_all
    · nlinarith
  · simp only [ne_eq, not_true_eq_false, false_iff]
    exact h

theorem OMA.bound (m k : ℕ) (hk : k < m ^ 2)
    (hO : ArithmeticFunction.cardFactors (m ^ 2 - k ^ 2) = 2) : a (m ^ 2) ≤ k ^ 2 := by
  unfold a
  rw [dif_pos ⟨k, hk, hO⟩]
  exact Nat.pow_le_pow_left (Nat.find_min' _ ⟨hk, hO⟩) 2

theorem OMA.wit (m p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) (hs : p + q = 2 * m) :
    (q - p) / 2 < m ^ 2 ∧
      ArithmeticFunction.cardFactors (m ^ 2 - ((q - p) / 2) ^ 2) = 2 := by
  have h2 := hp.two_le
  have e1 : m - (q - p) / 2 = p := by omega
  have e2 : m + (q - p) / 2 = q := by omega
  have hle : (q - p) / 2 ≤ m := by omega
  refine ⟨?_, ?_⟩
  · have : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
    omega
  · rw [OMA.sqsub m _ hle, e1, e2]
    exact (Nat.Prime.mul_isAlmostPrime_two hp hq).2

theorem OMA.solution : type_of% @OMA.S_oeis_a241922.main := by
  intro m hm
  refine ⟨?_, ?_⟩
  · rw [OMA.key]
    constructor
    · rintro ⟨k, hk, hO⟩
      rcases Nat.lt_or_ge k m with hkm | hkm
      · rw [OMA.sqsub m k hkm.le] at hO
        have h1 : m - k ≠ 0 := by omega
        have h2 : m + k ≠ 0 := by omega
        rw [ArithmeticFunction.cardFactors_mul h1 h2] at hO
        have hc1 := ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one (n := m - k)
        have hc2 := ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one (n := m + k)
        have hp1 := ArithmeticFunction.cardFactors_eq_one_iff_prime (n := m - k)
        have hp2 := ArithmeticFunction.cardFactors_eq_one_iff_prime (n := m + k)
        rcases Nat.lt_or_ge (ArithmeticFunction.cardFactors (m - k)) 2 with hl | hl
        · interval_cases hx : ArithmeticFunction.cardFactors (m - k)
          · right
            have : m - k = 1 := by tauto
            have e : m + k = 2 * m - 1 := by omega
            rw [← e]
            exact ⟨h2, by omega⟩
          · left
            exact ⟨m - k, m + k, hp1.mp rfl, hp2.mp (by omega), by omega⟩
        · have : ArithmeticFunction.cardFactors (m + k) = 0 := by omega
          have := hc2.mp this
          omega
      · have : m ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hkm 2
        rw [Nat.sub_eq_zero_of_le this] at hO
        simp at hO
    · rintro (⟨p, q, hp, hq, hs⟩ | hsp)
      · rcases le_total p q with h | h
        · exact ⟨_, OMA.wit m p q hp hq h hs⟩
        · exact ⟨_, OMA.wit m q p hq hp h (by omega)⟩
      · refine ⟨m - 1, ?_, ?_⟩
        · have : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
          omega
        · rw [OMA.sqsub m _ (by omega)]
          have e1 : m - (m - 1) = 1 := by omega
          have e2 : m + (m - 1) = 2 * m - 1 := by omega
          rw [e1, e2, one_mul]
          exact hsp.2
  · intro p q hp hq hpq hs
    obtain ⟨h1, h2⟩ := OMA.wit m p q hp hq hpq hs
    exact OMA.bound m _ h1 h2
