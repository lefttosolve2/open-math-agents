import OMAStatements.S_mo_424839
import Mathlib

theorem OMA.aux {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (p : ℕ) (hp : 2 ≤ p) (a : Γ)
    (ha : a ≠ 0) (h : a ^ p = a) : a = 1 := by
  rcases lt_trichotomy a 1 with h1 | h1 | h1
  · exfalso
    have : a ^ p < a := by
      have := pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr ha) h1 (show 1 < p by omega)
      simpa using this
    exact absurd h (ne_of_lt this)
  · exact h1
  · exfalso
    have : a < a ^ p := by
      have := pow_lt_pow_right₀ h1 (show 1 < p by omega)
      simpa using this
    exact absurd h (ne_of_gt this)


theorem OMA.solution : type_of% @OMA.S_mo_424839.main := by
  refine ⟨?_, ?_⟩
  · intro K Γ _ _ p hp _ _ v
    have hp2 : 2 ≤ p := hp.out.two_le
    constructor
    · intro h x hx
      have h1 := h x
      rw [frobeniusEquiv_apply, frobenius_def, map_pow] at h1
      exact OMA.aux p hp2 (v x) ((Valuation.ne_zero_iff v).mpr hx) h1
    · intro h x
      rw [frobeniusEquiv_apply, frobenius_def, map_pow]
      by_cases hx : x = 0
      · subst hx; simp [zero_pow (show p ≠ 0 by omega)]
      · rw [h x hx, one_pow]
  · intro h
    obtain ⟨Γ, _, v, ⟨x, hx0, hx1⟩, -⟩ := h (ZMod 2) (RingEquiv.refl _)
    fin_cases x
    · exact hx0 rfl
    · exact hx1 (map_one v)
