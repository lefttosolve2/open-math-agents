import OMAReductions.R_oeis_a361969_R1
import Mathlib

-- READY step oeis-a361969.R1.H2 | PR 115452 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a361969H2

lemma tA (p m : ℕ) (hp : p.Prime) (h : ¬ p ∣ m) : Nat.totient (p * m) = (p - 1) * Nat.totient m := by
  rw [Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hp).2 h), Nat.totient_prime hp]

lemma tB (p m : ℕ) (hp : p.Prime) (h : p ∣ m) : Nat.totient (p * m) = p * Nat.totient m :=
  Nat.totient_mul_of_prime_of_dvd hp h

lemma p7 : Nat.Prime 7 := by norm_num

lemma p43 : Nat.Prime 43 := by norm_num

lemma t6 (m : ℕ) (h2 : 2 ∣ m) (h3 : 3 ∣ m) : Nat.totient (6 * m) = 6 * Nat.totient m := by
  rw [show 6 * m = 2 * (3 * m) by ring, tB 2 _ Nat.prime_two (dvd_mul_of_dvd_right h2 3),
    tB 3 m Nat.prime_three h3]; ring

lemma t42 (m : ℕ) (h2 : 2 ∣ m) (h3 : 3 ∣ m) (h7 : 7 ∣ m) :
    Nat.totient (42 * m) = 42 * Nat.totient m := by
  rw [show 42 * m = 7 * (6 * m) by ring, tB 7 _ p7 (dvd_mul_of_dvd_right h7 6), t6 m h2 h3]; ring

lemma h1 (x : ℕ) (hx : 1 ≤ x) (h36 : ¬ 36 ∣ x) :
    ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x := by
  by_cases h2 : 2 ∣ x
  · obtain ⟨m, rfl⟩ := h2
    by_cases hm2 : 2 ∣ m
    · by_cases h3 : 3 ∣ m
      · obtain ⟨t, rfl⟩ := h3
        obtain ⟨u, hu⟩ := hm2
        have ht3 : ¬ 3 ∣ 2 * t := by
          rintro ⟨s, hs⟩
          exact h36 (Nat.dvd_of_mod_eq_zero (by omega))
        have ht2 : 2 ∣ 2 * t := dvd_mul_right 2 t
        refine ⟨2 * (2 * t), by omega, by omega, ?_⟩
        rw [show 2 * (3 * t) = 3 * (2 * t) by ring, tA 3 _ Nat.prime_three ht3,
          tB 2 _ Nat.prime_two ht2]
      · refine ⟨3 * m, by omega, by omega, ?_⟩
        rw [tA 3 m Nat.prime_three h3, tB 2 m Nat.prime_two hm2]
    · refine ⟨m, by omega, by omega, ?_⟩
      rw [tA 2 m Nat.prime_two hm2]; simp
  · refine ⟨2 * x, by omega, by omega, ?_⟩
    rw [tA 2 x Nat.prime_two h2]; simp

lemma h2 (x : ℕ) (h36 : 36 ∣ x) (h49 : ¬ 49 ∣ x) :
    ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x := by
  have hx0 : x ≠ 0 := by rintro rfl; exact h49 (dvd_zero 49)
  obtain ⟨c, rfl⟩ := h36
  by_cases h7 : 7 ∣ c
  · obtain ⟨d, rfl⟩ := h7
    have hd : ¬ 7 ∣ 36 * d := by
      rintro ⟨e, he⟩; exact h49 (Nat.dvd_of_mod_eq_zero (by omega))
    refine ⟨6 * (36 * d), by omega, by omega, ?_⟩
    rw [show 36 * (7 * d) = 7 * (36 * d) by ring, tA 7 _ p7 hd,
      t6 (36 * d) ⟨18 * d, by ring⟩ ⟨12 * d, by ring⟩]
  · have hc : ¬ 7 ∣ 6 * c := by
      intro h; exact h7 ((Nat.Coprime.dvd_mul_left (by norm_num)).1 h)
    refine ⟨7 * (6 * c), by omega, by omega, ?_⟩
    rw [tA 7 _ p7 hc, show 36 * c = 6 * (6 * c) by ring,
      t6 (6 * c) ⟨3 * c, by ring⟩ ⟨2 * c, by ring⟩]

lemma h3 (x : ℕ) (h36 : 36 ∣ x) (h49 : 49 ∣ x) (h43 : ¬ 1849 ∣ x) :
    ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x := by
  have hx0 : x ≠ 0 := by rintro rfl; exact h43 (dvd_zero 1849)
  have h1764 : 1764 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h36 h49
  obtain ⟨c, rfl⟩ := h1764
  by_cases hc43 : 43 ∣ c
  · obtain ⟨d, rfl⟩ := hc43
    have hd : ¬ 43 ∣ 1764 * d := by
      rintro ⟨e, he⟩; exact h43 (Nat.dvd_of_mod_eq_zero (by omega))
    refine ⟨42 * (1764 * d), by omega, by omega, ?_⟩
    rw [show 1764 * (43 * d) = 43 * (1764 * d) by ring, tA 43 _ p43 hd,
      t42 (1764 * d) ⟨882 * d, by ring⟩ ⟨588 * d, by ring⟩ ⟨252 * d, by ring⟩]
  · have hc : ¬ 43 ∣ 42 * c := by
      intro h; exact hc43 ((Nat.Coprime.dvd_mul_left (by norm_num)).1 h)
    refine ⟨43 * (42 * c), by omega, by omega, ?_⟩
    rw [tA 43 _ p43 hc, show 1764 * c = 42 * (42 * c) by ring,
      t42 (42 * c) ⟨21 * c, by ring⟩ ⟨14 * c, by ring⟩ ⟨6 * c, by ring⟩]

end LB5a361969H2

theorem OMA.solution : OMA.R_oeis_a361969_R1.H2 := LB5a361969H2.h2
