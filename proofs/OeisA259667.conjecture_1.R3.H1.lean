import OMAReductions.R_OeisA259667_conjecture_1_R3

-- Credit: @AlexZander-666
-- Target reduction: @julianibarz, open-math-agents main (Apache-2.0).
-- Uses Mathlib.Data.Nat.Choose.Lucas (Apache-2.0).
/-! The central binomial congruence modulo three by strong induction. -/

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R3.H1 := by
  unfold OMA.R_OeisA259667_conjecture_1_R3.H1
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro n
  refine Nat.strongRecOn (motive := fun k : ℕ =>
    k.centralBinom % 3 =
      if 2 ∈ Nat.digits 3 k then 0 else if k % 2 = 0 then 1 else 2) n ?_
  intro k ih
  by_cases hk : k = 0
  · subst k
    first | decide | simp [Nat.centralBinom]
  have hkpos : 0 < k := by omega
  have hlt : k / 3 < k := Nat.div_lt_self hkpos (by decide)
  have hrec : (k / 3).centralBinom % 3 =
      if 2 ∈ Nat.digits 3 (k / 3) then 0 else
        if (k / 3) % 2 = 0 then 1 else 2 := ih (k / 3) hlt
  have hLucas : (2 * k).choose k % 3 =
      (((2 * k) % 3).choose (k % 3) *
        ((2 * k) / 3).choose (k / 3)) % 3 :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := 3) (n := 2 * k) (k := k)
  rw [Nat.centralBinom_eq_two_mul_choose, hLucas,
    Nat.digits_def' (by norm_num) hkpos]
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with hr | hr | hr
  · have ha : (2 * k) % 3 = 0 := by omega
    have hb : (2 * k) / 3 = 2 * (k / 3) := by omega
    have hp : k % 2 = (k / 3) % 2 := by omega
    have hc : (0 : ℕ).choose 0 = 1 := by decide
    rw [ha, hr, hb, hc, one_mul, ← Nat.centralBinom_eq_two_mul_choose, hp]
    simpa [List.mem_cons] using hrec
  · have ha : (2 * k) % 3 = 2 := by omega
    have hb : (2 * k) / 3 = 2 * (k / 3) := by omega
    have hc : (2 : ℕ).choose 1 = 2 := by decide
    rw [ha, hr, hb, hc, ← Nat.centralBinom_eq_two_mul_choose,
      Nat.mul_mod 2 (k / 3).centralBinom 3, hrec]
    by_cases hmem : 2 ∈ Nat.digits 3 (k / 3)
    · norm_num [List.mem_cons, hmem]
    · by_cases hp : (k / 3) % 2 = 0
      · have hkp : k % 2 ≠ 0 := by omega
        norm_num [List.mem_cons, hmem, hp, hkp]
      · have hkp : k % 2 = 0 := by omega
        norm_num [List.mem_cons, hmem, hp, hkp]
  · have ha : (2 * k) % 3 = 1 := by omega
    have hc : (1 : ℕ).choose 2 = 0 := by decide
    rw [ha, hr, hc, zero_mul] <;> simp [List.mem_cons]
