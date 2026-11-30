import OMAStatements.S_mo_402282
import Mathlib.NumberTheory.FLT.Four

-- Problem: rational points of x^n + y^n = 1 for 4 ∣ n (MathOverflow 402282)
-- Upstream: formal-conjectures statements/mo-402282.lean (declaration OMA.S_mo_402282.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Fermat's theorem for exponent 4 (Mathlib's fermatLastTheoremFour) passes to every multiple
-- of 4; over ℚ it rules out x y ≠ 0, and x = 0 or y = 0 leaves t^n = 1, so t = ±1 (n even).

namespace OMA.P402282

theorem pm_one {n : ℕ} (hn : n ≠ 0) {t : ℚ} (h : t ^ n = 1) : t = 1 ∨ t = -1 := by
  have h1 : |t| ^ n = 1 := by rw [← abs_pow, h, abs_one]
  have h2 : |t| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg t) hn).1 h1
  exact (abs_eq zero_le_one).1 h2

end OMA.P402282

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn h4 x y
  have hn0 : n ≠ 0 := hn.ne'
  have hev : Even n := (even_iff_two_dvd.2 ((by norm_num : (2 : ℕ) ∣ 4).trans h4))
  constructor
  · intro h
    have hflt : FermatLastTheoremWith ℚ n :=
      fermatLastTheoremFor_iff_rat.1 (fermatLastTheoremFour.mono h4)
    by_cases hx : x = 0
    · subst hx
      rw [zero_pow hn0, zero_add] at h
      exact Or.inl ⟨rfl, OMA.P402282.pm_one hn0 h⟩
    by_cases hy : y = 0
    · subst hy
      rw [zero_pow hn0, add_zero] at h
      exact Or.inr ⟨rfl, OMA.P402282.pm_one hn0 h⟩
    exact absurd (by rw [one_pow]; exact h) (hflt x y 1 hx hy one_ne_zero)
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;>
      simp [zero_pow hn0, hev.neg_one_pow]
