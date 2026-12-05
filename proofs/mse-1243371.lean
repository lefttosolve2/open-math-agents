import OMAStatements.S_mse_1243371
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1243371.main := by
  intro x y z h hg
  have hc : ∀ t : ℤ, (5 : ℤ) ∣ t ↔ (t : ZMod 5) = 0 := fun t => by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd t 5).symm
  have hxy : ¬ ((5 : ℤ) ∣ x ∧ (5 : ℤ) ∣ y) := by
    rintro ⟨h1, h2⟩
    have := Int.dvd_gcd (c := 5) (by exact_mod_cast h1) (by exact_mod_cast h2)
    rw [hg] at this
    norm_num at this
  have h' : (x : ZMod 5) ^ 2 + (y : ZMod 5) ^ 2 = (z : ZMod 5) ^ 2 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) h
  have k1 : ∀ a b c : ZMod 5, a ^ 2 + b ^ 2 = c ^ 2 → a = 0 ∨ b = 0 ∨ c = 0 := by decide
  have k2 : ∀ a b c : ZMod 5, a ^ 2 + b ^ 2 = c ^ 2 → a = 0 → c = 0 → b = 0 := by decide
  have k3 : ∀ a b c : ZMod 5, a ^ 2 + b ^ 2 = c ^ 2 → b = 0 → c = 0 → a = 0 := by decide
  simp only [hc] at hxy ⊢
  refine ⟨k1 _ _ _ h', hxy, ?_, ?_⟩
  · rintro ⟨h1, h3⟩
    exact hxy ⟨h1, k2 _ _ _ h' h1 h3⟩
  · rintro ⟨h2, h3⟩
    exact hxy ⟨k3 _ _ _ h' h2 h3, h2⟩
