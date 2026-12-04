import OMAReductions.R_FortuneConjecture_fortune_conjecture_R1_H2_R1

/-!
Proof of `OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1.H1`.
-/

theorem OMA.solution : OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1.H1 := by
  intro h n
  match n with
  | 0 =>
    rw [FortuneConjecture.fortunateNumber_zero, Nat.nth_prime_one_eq_three]
    norm_num
  | 1 =>
    rw [FortuneConjecture.fortunateNumber_one, Nat.nth_prime_two_eq_five]
    norm_num
  | 2 =>
    rw [FortuneConjecture.fortunateNumber_two, Nat.nth_prime_three_eq_seven]
    norm_num
  | 3 =>
    rw [FortuneConjecture.fortunateNumber_three]
    have hlt : Nat.nth Nat.Prime 3 < Nat.nth Nat.Prime (3 + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by decide)
    rw [Nat.nth_prime_three_eq_seven] at hlt
    have hsq : 8 ^ 2 ≤ (Nat.nth Nat.Prime (3 + 1)) ^ 2 := Nat.pow_le_pow_left hlt 2
    omega
  | n + 4 =>
    obtain ⟨q, hq, hlo, hhi⟩ := h (n + 4) (by omega)
    have hle : FortuneConjecture.fortunateNumber (n + 4) ≤
        q - primorial (Nat.nth Nat.Prime (n + 4)) := by
      apply FortuneConjecture.fortunateNumber_le
      · omega
      · have hadd : primorial (Nat.nth Nat.Prime (n + 4)) +
            (q - primorial (Nat.nth Nat.Prime (n + 4))) = q := by omega
        rw [hadd]
        exact hq
    omega
