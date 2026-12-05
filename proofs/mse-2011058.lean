import OMAStatements.S_mse_2011058
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2011058.main := by
  intro a b c h
  have hc : ∀ t : ℤ, (11 : ℤ) ∣ t ↔ (t : ZMod 11) = 0 := fun t => by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd t 11).symm
  have k10 : ∀ x : ZMod 11, x ^ 10 = 0 ∨ x ^ 10 = 1 := by decide
  have k0 : ∀ x : ZMod 11, x ^ 10 = 0 → x = 0 := by decide
  have key : ∀ x : ZMod 11, x ^ 100 = 0 ∨ x ^ 100 = 1 := fun x => by
    rw [show (100 : ℕ) = 10 * 10 from rfl, pow_mul]
    rcases k10 x with h | h <;> rw [h] <;> simp
  have key0 : ∀ x : ZMod 11, x ^ 100 = 0 → x = 0 := fun x h => by
    rw [show (100 : ℕ) = 10 * 10 from rfl, pow_mul] at h
    rcases k10 x with h' | h'
    · exact k0 x h'
    · rw [h', one_pow] at h
      exact absurd h (by decide)
  have key3 : ∀ p q r : ZMod 11, (p = 0 ∨ p = 1) → (q = 0 ∨ q = 1) → (r = 0 ∨ r = 1) → p + q + r = 0 →
      p = 0 ∧ q = 0 ∧ r = 0 := by decide
  rw [hc] at h
  push_cast at h
  obtain ⟨h1, h2, h3⟩ := key3 _ _ _ (key a) (key b) (key c) h
  have da : (11 : ℤ) ∣ a := (hc a).mpr (key0 _ h1)
  have db : (11 : ℤ) ∣ b := (hc b).mpr (key0 _ h2)
  have dc : (11 : ℤ) ∣ c := (hc c).mpr (key0 _ h3)
  exact dvd_add (dvd_add (pow_dvd_pow_of_dvd da 100) (pow_dvd_pow_of_dvd db 100)) (pow_dvd_pow_of_dvd dc 100)
