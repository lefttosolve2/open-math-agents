import OMAStatements.S_mse_87352
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_87352.main := by
  intro G hp' hq' hadd
  obtain ⟨p, hp, hp0⟩ := hp'
  obtain ⟨q, hq, hq0⟩ := hq'
  have hmul : ∀ x ∈ G, ∀ n : ℕ, ((n : ℤ) + 1) * x ∈ G := by
    intro x hx n
    induction n with
    | zero => simpa using hx
    | succ k ih =>
      have := hadd _ ih _ hx
      convert this using 2
      push_cast
      ring
  have h0 : (0 : ℤ) ∈ G := by
    have := hadd _ (hmul p hp (-q - 1).toNat) _ (hmul q hq (p - 1).toNat)
    have e1 : (((-q - 1).toNat : ℕ) : ℤ) + 1 = -q := by omega
    have e2 : (((p - 1).toNat : ℕ) : ℤ) + 1 = p := by omega
    rw [e1, e2] at this
    have e3 : -q * p + p * q = 0 := by ring
    rw [e3] at this
    exact this
  have hmul' : ∀ x ∈ G, ∀ n : ℕ, (n : ℤ) * x ∈ G := by
    intro x hx n
    cases n with
    | zero => simpa using h0
    | succ k =>
      have := hmul x hx k
      push_cast
      exact this
  refine ⟨h0, ?_⟩
  intro a ha
  rcases lt_trichotomy a 0 with h | h | h
  · have := hadd _ (hmul' p hp (-a).toNat) _ (hmul' a ha (p - 1).toNat)
    have e1 : (((-a).toNat : ℕ) : ℤ) = -a := by omega
    have e2 : (((p - 1).toNat : ℕ) : ℤ) = p - 1 := by omega
    rw [e1, e2] at this
    have e3 : -a * p + (p - 1) * a = -a := by ring
    rw [e3] at this
    exact this
  · subst h
    simpa using h0
  · have := hadd _ (hmul' q hq a.toNat) _ (hmul' a ha (-q - 1).toNat)
    have e1 : ((a.toNat : ℕ) : ℤ) = a := by omega
    have e2 : (((-q - 1).toNat : ℕ) : ℤ) = -q - 1 := by omega
    rw [e1, e2] at this
    have e3 : a * q + (-q - 1) * a = -a := by ring
    rw [e3] at this
    exact this
