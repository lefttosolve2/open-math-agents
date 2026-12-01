import OMAReductions.R_OeisA259667_conjecture_1_R3

/-!
# Proof of OeisA259667.conjecture_1.R3.H1
-/

-- Credit: @julianibarz
theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R3.H1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    · let q : ℕ := n / 3
      have hluc : n.centralBinom % 3 =
          (((2 * n) % 3).choose (n % 3) * ((2 * n) / 3).choose q) % 3 := by
        rw [Nat.centralBinom_eq_two_mul_choose]
        exact Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * n) (k := n) (p := 3)
      have hdig : Nat.digits 3 n = (n % 3) :: Nat.digits 3 q :=
        Nat.digits_def' (by decide) hn
      have hqn : q < n := Nat.div_lt_self hn (by decide)
      have hih := ih q hqn
      have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hr with hr0 | hr1 | hr2
      · have h2m : (2 * n) % 3 = 0 := by omega
        have h2d : (2 * n) / 3 = 2 * q := by dsimp [q]; omega
        have hpar : n % 2 = q % 2 := by dsimp [q]; omega
        rw [hluc, h2m, hr0, h2d, show (0 : ℕ).choose 0 = 1 by decide, one_mul,
          ← Nat.centralBinom_eq_two_mul_choose, hih, hdig, hr0]
        have hmem : (2 ∈ (0 :: Nat.digits 3 q : List ℕ)) ↔ 2 ∈ Nat.digits 3 q := by simp
        simp only [hmem, hpar]
      · have h2m : (2 * n) % 3 = 2 := by omega
        have h2d : (2 * n) / 3 = 2 * q := by dsimp [q]; omega
        have hpar : (n % 2 = 0) ↔ ¬ (q % 2 = 0) := by dsimp [q]; omega
        rw [hluc, h2m, hr1, h2d, show (2 : ℕ).choose 1 = 2 by decide,
          ← Nat.centralBinom_eq_two_mul_choose, Nat.mul_mod, hih, hdig, hr1]
        have hmem : (2 ∈ (1 :: Nat.digits 3 q : List ℕ)) ↔ 2 ∈ Nat.digits 3 q := by simp
        simp only [hmem]
        by_cases h2q : 2 ∈ Nat.digits 3 q
        · simp [h2q, q]
        · by_cases hq2 : q % 2 = 0
          · have hn2 : ¬ n % 2 = 0 := fun h => hpar.mp h hq2
            simp [h2q, hq2, hn2, q]
          · have hn2 : n % 2 = 0 := hpar.mpr hq2
            simp [h2q, hq2, hn2, q]
      · have h2m : (2 * n) % 3 = 1 := by omega
        rw [hluc, h2m, hr2, show (1 : ℕ).choose 2 = 0 by decide, zero_mul, hdig, hr2]
        have hmem : 2 ∈ (2 :: Nat.digits 3 q : List ℕ) := by simp
        rw [if_pos hmem]
        decide
