import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2

-- Step Erdos396.erdos_396.R5.H3.R2.H1
-- Credit: @heftystepon123-bit

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R2.H1 := by
  intro P M D hP
  have hexp : ∀ n : ℕ, (n + 1) * 2 ^ (2 * n) ≤ 3 ^ (2 * n) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have h1 : 4 * (n + 2) ≤ 9 * (n + 1) := by omega
      calc (n + 1 + 1) * 2 ^ (2 * (n + 1))
          = 4 * (n + 2) * 2 ^ (2 * n) := by rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring
        _ ≤ 9 * (n + 1) * 2 ^ (2 * n) := Nat.mul_le_mul_right _ h1
        _ = 9 * ((n + 1) * 2 ^ (2 * n)) := by ring
        _ ≤ 9 * 3 ^ (2 * n) := Nat.mul_le_mul_left 9 ih
        _ = 3 ^ (2 * (n + 1)) := by rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring
  let r := 2 * (2 * D * P.card)
  let C := D * (1 + ∑ p ∈ P, ((p + 1) / 2) ^ r)
  refine ⟨r, max (16 * D ^ 2 * M) (4 * C), fun T hT => ?_⟩
  have hTM : 16 * D ^ 2 * M ≤ T := le_trans (le_max_left _ _) hT
  have hTC : 4 * C ≤ T := le_trans (le_max_right _ _) hT
  have hsqrt : 4 * D * Nat.sqrt (M * T) ≤ T := by
    have hsq : (4 * D * Nat.sqrt (M * T)) ^ 2 ≤ T ^ 2 := by
      calc (4 * D * Nat.sqrt (M * T)) ^ 2
          = 16 * D ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
        _ ≤ 16 * D ^ 2 * (M * T) := Nat.mul_le_mul_left _ (Nat.sqrt_le (M * T))
        _ = (16 * D ^ 2 * M) * T := by ring
        _ ≤ T * T := Nat.mul_le_mul_right T hTM
        _ = T ^ 2 := by ring
    nlinarith
  have hterm : ∀ p ∈ P, 3 ^ r * ((T / p ^ (r + 1)) * ((p + 1) / 2) ^ r) ≤ T * 2 ^ r := by
    intro p hp
    have h2p : 2 ≤ p := (hP p hp).two_le
    have hpr : 0 < p ^ r := pow_pos (by omega) r
    have h32 : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
    have hmul : p ^ r * (3 ^ r * ((T / p ^ (r + 1)) * ((p + 1) / 2) ^ r)) ≤ p ^ r * (T * 2 ^ r) := by
      calc p ^ r * (3 ^ r * ((T / p ^ (r + 1)) * ((p + 1) / 2) ^ r))
          ≤ p * (p ^ r * (3 ^ r * ((T / p ^ (r + 1)) * ((p + 1) / 2) ^ r))) :=
            Nat.le_mul_of_pos_left _ (by omega)
        _ = (T / p ^ (r + 1) * p ^ (r + 1)) * (3 * ((p + 1) / 2)) ^ r := by
            rw [pow_succ, mul_pow]; ring
        _ ≤ T * (2 * p) ^ r := Nat.mul_le_mul (Nat.div_mul_le_self T _) (Nat.pow_le_pow_left h32 r)
        _ = p ^ r * (T * 2 ^ r) := by rw [mul_pow]; ring
    exact Nat.le_of_mul_le_mul_left hmul hpr
  have hsum : 2 * D * ∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r ≤ T := by
    have h1 : 3 ^ r * ∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r ≤ P.card * (T * 2 ^ r) := by
      rw [mul_sum]
      exact (sum_le_sum hterm).trans (by simp [smul_eq_mul])
    have h2 : 2 * D * P.card * 2 ^ r ≤ 3 ^ r :=
      le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) (hexp (2 * D * P.card))
    have h3 : 3 ^ r * (2 * D * ∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r) ≤ 3 ^ r * T := by
      calc 3 ^ r * (2 * D * ∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r)
          = 2 * D * (3 ^ r * ∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r) := by ring
        _ ≤ 2 * D * (P.card * (T * 2 ^ r)) := Nat.mul_le_mul_left _ h1
        _ = (2 * D * P.card * 2 ^ r) * T := by ring
        _ ≤ 3 ^ r * T := Nat.mul_le_mul_right T h2
    exact Nat.le_of_mul_le_mul_left h3 (pow_pos (by omega : 0 < 3) r)
  have hsplit : ∑ p ∈ P, (T / p ^ (r + 1) + 1) * ((p + 1) / 2) ^ r =
      (∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r) + ∑ p ∈ P, ((p + 1) / 2) ^ r := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun p _ => by ring
  rw [hsplit]
  have h4 : 4 * (D * (Nat.sqrt (M * T) + 1 + ((∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r) +
      ∑ p ∈ P, ((p + 1) / 2) ^ r))) =
      4 * D * Nat.sqrt (M * T) + 4 * C + 2 * (2 * D * ∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r) := by
    dsimp only [C]; ring
  omega
