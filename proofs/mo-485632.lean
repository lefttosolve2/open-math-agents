import OMAStatements.S_mo_485632
import Mathlib

open OMA.S_mo_485632

theorem OMA.solution : type_of% @OMA.S_mo_485632.main := by
  intro a b c hsum hab
  have hb : b = c ^ 3 - a := by linear_combination hsum
  have hD : (E a c).Δ = 27 * a ^ 3 * b := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, E]
    grind
  have hc : (E a c).c₄ = 9 * c * (a + 9 * b) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, E]
    grind
  refine ⟨hD, hc, ?_, ?_⟩
  · intro ha hb0
    rw [hD, hc]
    push_cast
    ring
  · intro p hp hp3 ⟨h1, h2⟩
    rw [hD] at h1
    rw [hc] at h2
    have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h3 : ¬ (p : ℤ) ∣ 3 := by
      intro h
      have : p ∣ 3 := by exact_mod_cast h
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this)
    have h27 : ¬ (p : ℤ) ∣ 27 := by
      intro h
      exact h3 (pp.dvd_of_dvd_pow (n := 3) (by norm_num at h ⊢; exact h))
    have h9 : ¬ (p : ℤ) ∣ 9 := by
      intro h
      exact h3 (pp.dvd_of_dvd_pow (n := 2) (by norm_num at h ⊢; exact h))
    have hnot : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) := by
      rintro ⟨ha, hb⟩
      exact pp.not_unit (hab.isUnit_of_dvd' ha hb)
    have hab' : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
      rcases pp.dvd_or_dvd h1 with h | h
      · rcases pp.dvd_or_dvd h with h | h
        · grind
        · exact Or.inl (pp.dvd_of_dvd_pow h)
      · grind
    have hc' : (p : ℤ) ∣ c ∨ (p : ℤ) ∣ a + 9 * b := by
      rcases pp.dvd_or_dvd h2 with h | h
      · rcases pp.dvd_or_dvd h with h | h
        · grind
        · grind
      · grind
    rcases hab' with ha | hb'
    · rcases hc' with hc'' | hc''
      · have : (p : ℤ) ∣ b := by
          rw [hb]; exact dvd_sub (dvd_pow hc'' (by norm_num)) ha
        grind
      · have h9b : (p : ℤ) ∣ 9 * b := by
          have := dvd_sub hc'' ha; simpa using this
        rcases pp.dvd_or_dvd h9b with h | h
        · grind
        · grind
    · rcases hc' with hc'' | hc''
      · have : (p : ℤ) ∣ a := by
          have : a = c ^ 3 - b := by linear_combination hsum
          rw [this]; exact dvd_sub (dvd_pow hc'' (by norm_num)) hb'
        grind
      · have : (p : ℤ) ∣ a := by
          have := dvd_sub hc'' (dvd_mul_of_dvd_right hb' 9); simpa using this
        grind
