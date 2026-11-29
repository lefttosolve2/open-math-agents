import OMAStatements.S_oeis_a135936

/-! Thomas Baruchel's conjectures for OEIS A135936. With f(n,m) the right-hand side of the second formula,
the coefficient of x^(n-2m) in B_n is f(n,m), by induction on n with the recurrence B_(n+3) = x*B_(n+2) - B_(n+1):
f(n+3, m) = f(n+2, m) - f(n+1, m-1) is two applications of Pascal's rule (and B_n has no coefficients of the
wrong parity or above x^n). The first formula is the same expression rearranged. -/

namespace OMA.P_oeis_a135936

open OMA.S_oeis_a135936 Polynomial

def f (n m : ℕ) : ℤ := (-1) ^ m * (((n - m).choose m : ℤ) - 3 * (if m = 0 then 0 else ((n - m - 1).choose (m - 1) : ℤ)))

lemma B3 (n : ℕ) : B (n + 3) = X * B (n + 2) - B (n + 1) := rfl

lemma vanish : ∀ n j : ℕ, (n < j ∨ (n + j) % 2 = 1) → (B n).coeff j = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj
    match n, ih, hj with
    | 0, _, hj =>
      simp only [B, coeff_one]
      rw [if_neg (by omega)]
    | 1, _, hj =>
      simp only [B, coeff_X]
      rw [if_neg (by omega)]
    | 2, _, hj =>
      simp only [B, coeff_add, coeff_X_pow, coeff_C]
      rw [if_neg (by omega), if_neg (by omega)]; simp
    | n + 3, ih, hj =>
      rw [B3, coeff_sub]
      rcases j with _ | j
      · rw [coeff_X_mul_zero, ih (n + 1) (by omega) 0 (by omega)]; simp
      · rw [coeff_X_mul, ih (n + 2) (by omega) j (by omega), ih (n + 1) (by omega) (j + 1) (by omega)]; simp

lemma ident (n k : ℕ) (hk : 2 * (k + 1) ≤ n + 3) : f (n + 3) (k + 1) = f (n + 2) (k + 1) - f (n + 1) k := by
  obtain ⟨b, rfl⟩ : ∃ b, n = k + b := ⟨n - k, by omega⟩
  unfold f
  rw [if_neg (by omega), if_neg (by omega),
    show k + b + 3 - (k + 1) = b + 2 by omega, show b + 2 - 1 = b + 1 by omega,
    show k + b + 2 - (k + 1) = b + 1 by omega, show b + 1 - 1 = b by omega,
    show k + b + 1 - k = b + 1 by omega, show k + 1 - 1 = k by omega,
    Nat.choose_succ_succ (b + 1) k]
  rcases k with _ | k
  · simp only [if_pos, Nat.choose_zero_right]
    push_cast; ring
  · rw [if_neg (by omega), show k + 1 - 1 = k by omega, Nat.choose_succ_succ b k]
    push_cast; ring

lemma value : ∀ n m : ℕ, 2 * m ≤ n → (B n).coeff (n - 2 * m) = f n m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hm
    match n, ih, hm with
    | 0, _, hm =>
      obtain rfl : m = 0 := by omega
      simp [B, f]
    | 1, _, hm =>
      obtain rfl : m = 0 := by omega
      simp [B, f]
    | 2, _, hm =>
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · simp [B, f, coeff_X_pow, coeff_C]
      · simp [B, f, coeff_X_pow, coeff_C]
    | n + 3, ih, hm =>
      rw [B3, coeff_sub]
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · have h2 := ih (n + 2) (by omega) 0 (by omega)
        rw [show n + 2 - 2 * 0 = n + 2 by omega] at h2
        rw [show n + 3 - 2 * 0 = (n + 2) + 1 by omega, coeff_X_mul, h2,
          vanish (n + 1) (n + 2 + 1) (by omega)]
        simp [f]
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [ident n k hm]
        have h1 : (B (n + 1)).coeff (n + 3 - 2 * (k + 1)) = f (n + 1) k := by
          rw [show n + 3 - 2 * (k + 1) = n + 1 - 2 * k by omega]
          exact ih (n + 1) (by omega) k (by omega)
        rw [h1]
        by_cases he : 2 * (k + 1) = n + 3
        · rw [show n + 3 - 2 * (k + 1) = 0 by omega, coeff_X_mul_zero]
          have h0 : f (n + 2) (k + 1) = 0 := by
            unfold f
            rw [if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
            simp
          rw [h0]
        · rw [show n + 3 - 2 * (k + 1) = (n + 2 - 2 * (k + 1)) + 1 by omega, coeff_X_mul,
            ih (n + 2) (by omega) (k + 1) (by omega)]

theorem main_proof : ∀ n m : ℕ, 2 * m ≤ n →
    T n m = 4 * A115139 (n + 1) m - 3 * A132460 n m ∧
    T n m = (-1) ^ m * (((n - m).choose m : ℤ) - 3 * (if m = 0 then 0 else ((n - m - 1).choose (m - 1) : ℤ))) := by
  intro n m hm
  have hv : T n m = f n m := value n m hm
  refine ⟨?_, hv⟩
  rw [hv]
  unfold f A115139 A132460
  rw [show n + 1 - 1 - m = n - m by omega]
  ring

end OMA.P_oeis_a135936

theorem OMA.solution : type_of% @OMA.S_oeis_a135936.main :=
  OMA.P_oeis_a135936.main_proof
