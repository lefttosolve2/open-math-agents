import OMAStatements.S_oeis_a093511
import Mathlib

namespace LTS_A093511

open OMA.S_oeis_a093511

theorem tb : ∀ x, x < 8 → (Nat.testBit 45 x = true ↔ (x = 0 ∨ x = 2 ∨ x = 3 ∨ x = 5)) := by
  decide

theorem pb_le (m : ℕ) : primeBit m ≤ 1 := by
  unfold primeBit
  split_ifs <;> omega

theorem pb_one {m : ℕ} (h : m.Prime) : primeBit m = 1 := if_pos h

theorem pb_zero {m : ℕ} (h : ¬ m.Prime) : primeBit m = 0 := if_neg h

theorem pb_iff (m : ℕ) : primeBit m = 1 ↔ m.Prime := by
  unfold primeBit
  split_ifs with h <;> simp [h]

theorem cell_iff (n : ℕ) : cell n ↔
    (4 * primeBit (n - 2) + 2 * primeBit (n - 1) + primeBit n = 0 ∨
     4 * primeBit (n - 2) + 2 * primeBit (n - 1) + primeBit n = 2 ∨
     4 * primeBit (n - 2) + 2 * primeBit (n - 1) + primeBit n = 3 ∨
     4 * primeBit (n - 2) + 2 * primeBit (n - 1) + primeBit n = 5) := by
  unfold cell
  have h1 := pb_le (n - 2)
  have h2 := pb_le (n - 1)
  have h3 := pb_le n
  exact tb _ (by omega)

theorem np_even (m k : ℕ) (hm : m = 2 * k) (h4 : 4 ≤ m) : ¬ m.Prime := by
  intro h
  have := h.eq_one_or_self_of_dvd 2 ⟨k, hm⟩
  omega

theorem exists_next (p : ℕ) (hp : p.Prime) : ∃ q, consecutive p q := by
  classical
  have hq := Nat.exists_infinite_primes (p + 1)
  refine ⟨Nat.find hq, hp, (Nat.find_spec hq).2, ?_, ?_⟩
  · have := (Nat.find_spec hq).1
    omega
  · intro r h1 h2 hr
    have := Nat.find_min' hq ⟨h1, hr⟩
    omega

theorem exists_prev (m : ℕ) (h5 : 5 ≤ m) :
    ∃ p, p.Prime ∧ 5 ≤ p ∧ p ≤ m ∧ ∀ r, p < r → r ≤ m → ¬ r.Prime := by
  classical
  refine ⟨Nat.findGreatest Nat.Prime m, Nat.findGreatest_spec h5 Nat.prime_five,
    Nat.le_findGreatest h5 Nat.prime_five, Nat.findGreatest_le m, ?_⟩
  intro r h1 h2
  exact Nat.findGreatest_is_greatest h1 h2

theorem bookend_ge {n : ℕ} (h : bookend n) : 6 ≤ n := by
  obtain ⟨p, q, h5, -, h1, -⟩ := h
  omega

theorem key (n : ℕ) : transformed n ↔ constructed n := by
  rcases (by omega : n ≤ 5 ∨ 6 ≤ n) with hn | hn
  · have hb : ¬ bookend n := fun h => by
      have := bookend_ge h
      omega
    unfold constructed
    simp only [hb, or_false]
    unfold transformed
    rw [cell_iff]
    interval_cases n <;> norm_num [primeBit]
  · have h0 : 0 < n := by omega
    by_cases hA : (n - 1).Prime
    · obtain ⟨k, hk⟩ := hA.odd_of_ne_two (by omega)
      have hn' : ¬ n.Prime := np_even n (k + 1) (by omega) (by omega)
      have hn2 : ¬ (n - 2).Prime := np_even (n - 2) k (by omega) (by omega)
      constructor
      · intro _
        right; right; right
        obtain ⟨q, hq⟩ := exists_next (n - 1) hA
        refine ⟨n - 1, q, by omega, hq, by omega, ?_, ?_⟩
        · have := hq.2.2.1
          omega
        · right
          refine ⟨by omega, ?_⟩
          intro h
          apply hn'
          rw [h]
          exact hq.2.1
      · intro _
        refine ⟨h0, ?_⟩
        rw [cell_iff, pb_zero hn2, pb_one hA, pb_zero hn']
        decide
    · have hn7 : 7 ≤ n := by
        by_contra h
        have h6 : n = 6 := by omega
        apply hA
        rw [h6]
        norm_num
      have hT : transformed n ↔ ((n - 2).Prime ↔ n.Prime) := by
        unfold transformed
        rw [cell_iff, pb_zero hA, ← pb_iff (n - 2), ← pb_iff n]
        have := pb_le (n - 2)
        have := pb_le n
        omega
      rw [hT]
      constructor
      · intro hiff
        right; right; right
        obtain ⟨p, hp, hp5, hpm, hgr⟩ := exists_prev (n - 1) (by omega)
        have hpn : p ≤ n - 2 := by
          rcases (by omega : p ≤ n - 2 ∨ p = n - 1) with h | h
          · exact h
          · exact absurd (by rw [← h]; exact hp) hA
        obtain ⟨q, hq⟩ := exists_next p hp
        obtain ⟨-, hqp, hpq, hqmin⟩ := hq
        have hqn : n ≤ q := by
          by_contra h
          exact hgr q hpq (by omega) hqp
        refine ⟨p, q, hp5, ⟨hp, hqp, hpq, hqmin⟩, by omega, by omega, ?_⟩
        by_cases hq2 : q = p + 2
        · left
          exact hq2
        · right
          constructor
          · intro h
            have hnP : n.Prime := hiff.mp (by rw [show n - 2 = p by omega]; exact hp)
            have : q ≤ n := by
              by_contra h'
              exact hqmin n (by omega) (by omega) hnP
            omega
          · intro h
            have hn2P : (n - 2).Prime := hiff.mpr (by rw [h]; exact hqp)
            have : n - 2 ≤ p := by
              by_contra h'
              exact hgr (n - 2) (by omega) (by omega) hn2P
            omega
      · rintro (h | h | h | hb)
        · omega
        · omega
        · omega
        · obtain ⟨p, q, hp5, ⟨hp, hqp, hpq, hqmin⟩, h1, h2, h3⟩ := hb
          have hnq : n ≤ q := by
            by_contra h
            apply hA
            rw [show n - 1 = q by omega]
            exact hqp
          have hnp : p + 2 ≤ n := by
            by_contra h
            apply hA
            rw [show n - 1 = p by omega]
            exact hp
          rcases h3 with h3 | ⟨h3a, h3b⟩
          · rw [show n - 2 = p by omega, show n = q by omega]
            exact iff_of_true hp hqp
          · have hnP : ¬ n.Prime := fun h => hqmin n (by omega) (by omega) h
            have hn2P : ¬ (n - 2).Prime := fun h => hqmin (n - 2) (by omega) (by omega) h
            exact iff_of_false hn2P hnP

end LTS_A093511

open OMA.S_oeis_a093511 in
theorem OMA.solution : type_of% @OMA.S_oeis_a093511.main := by
  intro n _
  have h : transformed = constructed := funext fun m => propext (LTS_A093511.key m)
  unfold a b
  rw [h]
