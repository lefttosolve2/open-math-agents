import OMAStatements.S_oeis_a235334

/-!
# Reduction oeis-a235334.R1 of A235334
Credit: @hkvst

The hypothesis forces n + 1 = s^2 and 2 s to be a square, so s = 2 u^2 and
n = (2 u^2 - 1) (2 u^2 + 1). The two remaining steps are precisely the primality
of the two factors.
-/

namespace OMA.R_oeis_a235334_R1

/-- Every `n` of the form `(2u^2)^2 - 1` whose divisor sums `d + n / d` are all squares
has `2u^2 - 1` prime. -/
def H1 : Prop :=
  ∀ (n u : ℕ), 3 < n → n = (2 * u ^ 2) ^ 2 - 1 →
    (∀ d : ℕ, d ∣ n → IsSquare (d + n / d)) → (2 * u ^ 2 - 1).Prime

/-- The same for the second factor `2u^2 + 1`. -/
def H2 : Prop :=
  ∀ (n u : ℕ), 3 < n → n = (2 * u ^ 2) ^ 2 - 1 →
    (∀ d : ℕ, d ∣ n → IsSquare (d + n / d)) → (2 * u ^ 2 + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235334.main := by
  intro h1 h2 n hn h
  have hnpos : 0 < n := by omega
  -- `1 * n = n` gives that `n + 1` is a square.
  have hsq : IsSquare (n + 1) := by
    have := h 1 n (by norm_num) hnpos (by ring)
    simpa [Nat.add_comm] using this
  obtain ⟨s, hs⟩ := hsq
  -- n + 1 = s * s, hence s >= 3.
  have hs3 : 3 ≤ s := by nlinarith
  -- Writing s = t + 1, the product (s - 1) * (s + 1) is n.
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have ht : t * (t + 2) = n := by
    simp only [Nat.succ_eq_add_one] at hs
    nlinarith
  -- Hence 2 * s is a square.
  have h2s : IsSquare (2 * (t + 1)) := by
    have := h t (t + 2) (by omega) (by omega) (by simpa [Nat.succ_eq_add_one] using ht)
    have harg : t + (t + 2) = 2 * (t + 1) := by ring
    simpa [harg] using this
  obtain ⟨r, hr⟩ := h2s
  -- r * r = 2 * (t + 1), so r is even, r = 2 * u, and t + 1 = 2 * u ^ 2.
  have h2dvd : 2 ∣ r := by
    refine Nat.Prime.dvd_of_dvd_pow (p := 2) (n := 2) (by norm_num) ?_
    exact ⟨t + 1, by simpa [pow_two] using hr.symm⟩
  obtain ⟨u, rfl⟩ := h2dvd
  have hs_eq : t + 1 = 2 * u ^ 2 := by
    have h4 : 2 * (t + 1) = 2 * (2 * u ^ 2) := by
      rw [hr]
      ring
    exact Nat.mul_left_cancel (by norm_num) h4
  have hu : 0 < u := by nlinarith
  -- The divisor-square hypothesis in the form used by H1 and H2.
  have hdiv : ∀ d : ℕ, d ∣ n → IsSquare (d + n / d) := by
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hnpos
    have hbpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hnpos hd) hdpos
    have hprod : d * (n / d) = n := Nat.mul_div_cancel' hd
    have := h d (n / d) hdpos hbpos hprod
    simpa using this
  -- Apply the two hypotheses.
  have hn_eq : n = (2 * u ^ 2) ^ 2 - 1 := by
    rw [← hs_eq]
    have hcalc : (t + 1) ^ 2 - 1 = t * (t + 2) := by
      have hsq' : (t + 1) ^ 2 = t * (t + 2) + 1 := by ring
      omega
    rw [hcalc]
    exact ht.symm
  have hp1 : (2 * u ^ 2 - 1).Prime := h1 n u hn hn_eq hdiv
  have hp2 : (2 * u ^ 2 + 1).Prime := h2 n u hn hn_eq hdiv
  refine ⟨⟨2 * u ^ 2 - 1, hp1, ?_, ?_⟩, ?_⟩
  · -- `p + 2 = 2 * u ^ 2 + 1`
    have hpt : 2 * u ^ 2 - 1 = t := by omega
    rw [hpt]
    have h : t + 2 = 2 * u ^ 2 + 1 := by omega
    rw [h]
    exact hp2
  · -- `n = (2u^2 - 1) * (2u^2 + 1)`
    rw [hs_eq.symm]
    rw [show t + 1 - 1 = t by omega, show t + 1 + 1 = t + 2 by omega]
    exact ht.symm
  · -- `IsSquare (n + 1)`
    exact ⟨t + 1, by simpa [pow_two] using hs⟩

end OMA.R_oeis_a235334_R1
