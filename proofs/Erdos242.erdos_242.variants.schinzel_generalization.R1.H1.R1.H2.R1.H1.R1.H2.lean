import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1

theorem L1 : ∀ (p : ℕ), p % 420 = 181 → 14 ∣ p + 1 := by
  intro p hp
  refine ⟨30 * (p / 420) + 13, ?_⟩
  have h := Nat.mod_add_div p 420
  omega

theorem L2 : ∀ (p v : ℕ), 3 < v → p + 3 = 14 * v → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (5 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  intro p v hv h
  have hp : 0 < p := by omega
  have hvp : v < p := by omega
  refine ⟨3 * v, 3 * p, p * v, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [Nat.mul_comm 3 p]
    exact Nat.mul_lt_mul_of_pos_left hv hp
  · have hq : (p : ℚ) + 3 = 14 * (v : ℚ) := by
      exact_mod_cast h
    have hpq : (p : ℚ) = 14 * (v : ℚ) - 3 := by
      linarith
    have hvq : (3 : ℚ) < (v : ℚ) := by
      exact_mod_cast hv
    have hv0 : (v : ℚ) ≠ 0 := ne_of_gt (by linarith)
    have hd0 : 14 * (v : ℚ) - 3 ≠ 0 := ne_of_gt (by linarith)
    push_cast
    rw [hpq]
    field_simp [hv0, hd0] <;> ring

theorem L3 : ∀ (p : ℕ), p % 420 = 361 → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (5 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  intro p hp
  have h := Nat.mod_add_div p 420
  rw [hp] at h
  exact L2 p (30 * (p / 420) + 26) (by omega) (by omega)

theorem L4 : ∀ᶠ p : ℕ in Filter.atTop, p.Prime → (p % 420 = 181 ∨ p % 420 = 361) → (∀ q : ℕ, 2 ≤ q → q ≤ p → q ∣ p + 1 → ¬ (5 ∣ q + 1)) → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (5 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  filter_upwards [Filter.eventually_ge_atTop (14 : ℕ)] with p hp
  intro _ hres hq
  rcases hres with h181 | h361
  · exact (hq 14 (by decide) hp (L1 p h181) (by decide)).elim
  · exact L3 p h361

theorem OMA.solution : OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1.H2 := by
  exact L4
