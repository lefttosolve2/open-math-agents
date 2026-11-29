import OMAStatements.S_oeis_a165719
import Mathlib

namespace OMA.A165719H

lemma part1 (k : ℕ) (hk : 1 ≤ k) :
    (8 ∣ k * (k + 9)) ↔ ∃ m : ℕ, 1 ≤ m ∧ (k = 8 * m - 1 ∨ k = 8 * m) := by
  constructor
  · intro h
    have h8 : k % 8 = 0 ∨ k % 8 = 7 := by
      have : (k * (k + 9)) % 8 = 0 := Nat.mod_eq_zero_of_dvd h
      have hm : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
      rw [Nat.mul_mod, Nat.add_mod] at this
      interval_cases (k % 8) <;> simp_all
    rcases h8 with h8 | h8
    · exact ⟨k / 8, by omega, Or.inr (by omega)⟩
    · exact ⟨k / 8 + 1, by omega, Or.inl (by omega)⟩
  · rintro ⟨m, hm, h | h⟩
    · subst h
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      rw [show 8 * (j + 1) - 1 = 8 * j + 7 by omega]
      exact ⟨(8 * j + 7) * (j + 2), by ring⟩
    · subst h; exact ⟨m * (8 * m + 9), by ring⟩

end OMA.A165719H

open OMA.A165719H in
theorem OMA.solution : type_of% @OMA.S_oeis_a165719.main := by
  refine ⟨part1, ?_⟩
  intro v
  constructor
  · rintro ⟨⟨k, hk, hkv⟩, hp⟩
    have hd : 8 ∣ k * (k + 9) := ⟨v, hkv⟩
    obtain ⟨m, hm, h | h⟩ := (part1 k hk).1 hd
    · exfalso
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have hk' : k = 8 * j + 7 := by omega
      subst hk'
      have : v = (8 * j + 7) * (j + 2) := by nlinarith
      subst this
      have := Nat.prime_mul_iff.1 hp
      omega
    · subst h
      have : v = m * (8 * m + 9) := by nlinarith
      subst this
      rcases Nat.prime_mul_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · subst h2; norm_num
  · rintro rfl
    exact ⟨⟨8, by norm_num, by norm_num⟩, by norm_num⟩
