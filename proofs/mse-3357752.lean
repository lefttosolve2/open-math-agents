import OMAStatements.S_mse_3357752
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3357752.main := by
  have key : ∀ c : ℕ, ∀ a b : ℕ, 0 < a → 0 < b → 0 < c → 4 * a ^ 3 + 2 * b ^ 3 ≠ c ^ 3 := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro a b ha hb hc h
      have dc : 2 ∣ c ^ 3 := ⟨2 * a ^ 3 + b ^ 3, by rw [← h]; ring⟩
      obtain ⟨c', rfl⟩ : 2 ∣ c := Nat.prime_two.dvd_of_dvd_pow dc
      have h1 : 2 * a ^ 3 + b ^ 3 = 4 * c' ^ 3 := by
        have e : (2 * c') ^ 3 = 8 * c' ^ 3 := by ring
        rw [e] at h
        linarith
      have d2a : 2 ∣ 2 * a ^ 3 := ⟨a ^ 3, rfl⟩
      have dsum : 2 ∣ 2 * a ^ 3 + b ^ 3 := by
        rw [h1]
        exact ⟨2 * c' ^ 3, by ring⟩
      have db : 2 ∣ b ^ 3 := (Nat.dvd_add_right d2a).mp dsum
      obtain ⟨b', rfl⟩ : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow db
      have h2 : a ^ 3 + 4 * b' ^ 3 = 2 * c' ^ 3 := by
        have e : (2 * b') ^ 3 = 8 * b' ^ 3 := by ring
        rw [e] at h1
        linarith
      have d4b : 2 ∣ 4 * b' ^ 3 := ⟨2 * b' ^ 3, by ring⟩
      have dsum2 : 2 ∣ a ^ 3 + 4 * b' ^ 3 := by
        rw [h2]
        exact ⟨c' ^ 3, rfl⟩
      have da : 2 ∣ a ^ 3 := (Nat.dvd_add_left d4b).mp dsum2
      obtain ⟨a', rfl⟩ : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow da
      have h3 : 4 * a' ^ 3 + 2 * b' ^ 3 = c' ^ 3 := by
        have e : (2 * a') ^ 3 = 8 * a' ^ 3 := by ring
        rw [e] at h2
        linarith
      exact ih c' (by omega) a' b' (by omega) (by omega) (by omega) h3
  rintro ⟨a, b, c, ha, hb, hc, h⟩
  exact key c a b ha hb hc h
