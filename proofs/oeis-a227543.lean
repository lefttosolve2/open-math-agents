import OMAStatements.S_oeis_a227543

/-! Let Pi d = B 0 * B 1 * ... * B d. The continued fraction gives Pi 0 = 1 + f(0)*x*Pi 1 and
Pi (d+1) = Pi d + f(d+1)*x*Pi (d+2); these are exactly the relations satisfied by the series
sum_k P(k+d, k) x^k, so [x^n] Pi d = P(n+d, n) by induction on n and then on d. -/

open PowerSeries

namespace A227543Aux

open OMA.S_oeis_a227543

variable {R : Type} [CommRing R]

noncomputable def Pi (B : ℕ → R⟦X⟧) (d : ℕ) : R⟦X⟧ := ∏ i ∈ Finset.range (d + 1), B i

theorem P_zero (f : ℕ → R) (n : ℕ) : P f n 0 = 1 := by
  cases n <;> rw [P]

theorem P_lt (f : ℕ → R) (n k : ℕ) (h : n < k + 1) : P f n (k + 1) = 0 := by
  cases n with
  | zero => rw [P]
  | succ n => rw [P, if_pos h]

theorem P_succ (f : ℕ → R) (n k : ℕ) (h : k ≤ n) :
    P f (n + 1) (k + 1) = P f n (k + 1) + f (n - k) * P f (n + 1) k := by
  rw [P, if_neg (by omega)]

end A227543Aux

open OMA.S_oeis_a227543 A227543Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a227543.main := by
  intro R _ f B hB
  have hB' : ∀ k, B k = 1 + C (f k) * X * B (k + 1) * B k := fun k => by
    linear_combination hB k
  have hc : ∀ k, constantCoeff (B k) = 1 := by
    intro k
    have h := congrArg constantCoeff (hB k)
    simpa using h
  have hPic : ∀ d, coeff 0 (Pi B d) = 1 := by
    intro d
    rw [coeff_zero_eq_constantCoeff_apply, Pi, map_prod]
    simp [hc]
  have e1 : ∀ d, Pi B (d + 1) = Pi B d * B (d + 1) := fun d => Finset.prod_range_succ _ _
  have hPi0 : Pi B 0 = 1 + C (f 0) * X * Pi B 1 := by
    rw [e1 0]
    have h0 : Pi B 0 = B 0 := by simp [Pi]
    rw [h0]
    linear_combination hB' 0
  have hPis : ∀ d, Pi B (d + 1) = Pi B d + C (f (d + 1)) * X * Pi B (d + 2) := by
    intro d
    rw [show d + 2 = (d + 1) + 1 from rfl, e1 (d + 1), e1 d]
    linear_combination (Pi B d) * hB' (d + 1)
  have claim : ∀ n d, coeff n (Pi B d) = P f (n + d) n := by
    intro n
    induction n with
    | zero =>
      intro d
      rw [hPic, Nat.zero_add, P_zero]
    | succ n ih =>
      intro d
      induction d with
      | zero =>
        rw [hPi0, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_one, if_neg (by omega),
          zero_add, ih 1]
        rw [show n + 1 + 0 = n + 1 from rfl, P_succ f n n le_rfl, P_lt f n n (by omega),
          Nat.sub_self, zero_add, Nat.add_comm n 1]
      | succ d ihd =>
        rw [hPis d, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul, ihd, ih (d + 2)]
        rw [show n + 1 + (d + 1) = (n + d + 1) + 1 by omega, P_succ f (n + d + 1) n (by omega),
          show n + d + 1 - n = d + 1 by omega, show n + d + 1 + 1 = n + (d + 2) by omega,
          show n + d + 1 = n + 1 + d by omega]
  intro n
  have h := claim n 0
  have h0 : Pi B 0 = B 0 := by simp [Pi]
  rw [h0, Nat.add_zero] at h
  exact h
