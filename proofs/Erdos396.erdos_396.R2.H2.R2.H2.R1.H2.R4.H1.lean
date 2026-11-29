import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4
-- Credit: @diesimones
-- H1 := ∀ n p : ℕ, p.Prime → 2 < p → 2 * (n % p) < p →     ((∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) ↔       (∃ r : ℕ, 1 ≤ r ∧ p < 2 * ((n / p ^ r) % p)))

lemma oma_small (n p : ℕ) (hp : 2 ≤ p) : ∀ j : ℕ,
    (∀ i < j, 2 * (n / p ^ i % p) ≤ p - 1) → 2 * (n % p ^ j) ≤ p ^ j - 1 := by
  intro j
  induction j with
  | zero => intro _; simp [Nat.mod_one]
  | succ j ih =>
    intro h
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h j (by omega)
    have hA : 1 ≤ p ^ j := Nat.one_le_pow _ _ (by omega)
    have h3 : p ^ j * (2 * (n / p ^ j % p)) ≤ p ^ j * (p - 1) := Nat.mul_le_mul_left _ h2
    have h4 : p ^ j * (p - 1) = p ^ j * p - p ^ j := Nat.mul_sub_one _ _
    rw [Nat.mod_pow_succ, pow_succ]
    have h5 : p ^ j ≤ p ^ j * p := Nat.le_mul_of_pos_right _ (by omega)
    have h6 : 2 * (n % p ^ j + p ^ j * (n / p ^ j % p)) =
        2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j % p)) := by ring
    omega

lemma oma_up (n p r : ℕ) (hr : p ≤ 2 * (n / p ^ r % p)) : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
  rw [Nat.mod_pow_succ, pow_succ]
  have h1 : p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ hr
  nlinarith [Nat.zero_le (n % p ^ r)]

lemma oma_down (n p j : ℕ) (hp : 2 ≤ p) (h0 : 2 * (n % p) < p)
    (hne : ∀ r, 1 ≤ r → 2 * (n / p ^ r % p) ≤ p - 1) (hj : p ^ j ≤ 2 * (n % p ^ j)) : False := by
  have := oma_small n p hp j (fun i hi => by
    rcases i with _ | i
    · simp only [pow_zero, Nat.div_one]
      omega
    · exact hne (i + 1) (by omega))
  have : 1 ≤ p ^ j := Nat.one_le_pow _ _ (by omega)
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4.H1 := by
  intro n p hp hp2 h0
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  constructor
  · rintro ⟨j, hj2, hj⟩
    by_contra hne
    push_neg at hne
    exact oma_down n p j hp.two_le h0 (fun r hr => by have := hne r hr; omega) hj
  · rintro ⟨r, hr1, hr⟩
    exact ⟨r + 1, by omega, oma_up n p r (by omega)⟩

