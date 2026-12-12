import OMAStatements.S_oeis_a373783
import Mathlib


namespace SeatingArrangements
open PowerSeries

noncomputable def q0 : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n + 1).factorial : ℚ)

 theorem qa :
    X ^ 2 * derivative ℚ q0 + (2 * X - 1) * q0 + 1 = 0 := by
  rw [show (2 * X - 1) * q0 = X * q0 + X * q0 - q0 by ring]
  ext n
  rcases n with _ | n
  · norm_num [q0]
  rcases n with _ | n
  · norm_num [q0, coeff_X_pow_mul', coeff_succ_X_mul, coeff_derivative]
  · simp [q0, coeff_X_pow_mul', coeff_succ_X_mul, coeff_derivative, Nat.factorial_succ]
    ring

end SeatingArrangements

namespace SeatingArrangements
open PowerSeries
noncomputable def S : PowerSeries ℚ := 1 + X + X^2
noncomputable def Q : PowerSeries ℚ := X^3 * (1+X)
noncomputable def G : PowerSeries ℚ := X * S^2 * q0.subst Q
noncomputable def D : PowerSeries ℚ := X^4 * (1+X)^2 * S
noncomputable def E : PowerSeries ℚ :=
  (2*Q-1)*(3+4*X)*S - X^3*(1+X)^2*(1+3*X+5*X^2)
noncomputable def H : PowerSeries ℚ := X*(3+4*X)*S^3

theorem qd : HasSubst Q := HasSubst.of_constantCoeff_zero' (by simp [Q])
theorem qe : derivative ℚ Q = X^2*(3+4*X) := by
  simp [Q, Derivation.leibniz, derivative_pow]
  ring

theorem qc : derivative ℚ S = 1+2*X := by
  simp [S, derivative_pow]

theorem q3 :
    Q^2 * (derivative ℚ q0).subst Q +
      (2*Q-1)*q0.subst Q + 1 = 0 := by
  have h := congrArg (substAlgHom qd) qa
  simpa only [map_add, map_mul, map_sub, map_pow, map_ofNat, map_one, map_zero,
    substAlgHom_X, coe_substAlgHom] using h

theorem G_ode : D * derivative ℚ G + E*G + H = 0 := by
  have hS : S ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    norm_num [S] at this
  have hX : (X : PowerSeries ℚ) ≠ 0 := X_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hX) hS)
  rw [mul_zero]
  calc
    (X^3*S)*(D*derivative ℚ G+E*G+H) =
        X^4*(3+4*X)*S^4 *
          (Q^2 * (derivative ℚ q0).subst Q +
           (2*Q-1)*q0.subst Q+1) := by
      simp only [G, Derivation.leibniz, derivative_pow, derivative_X, derivative_subst qd,
        qc, qe]
      dsimp [D, E, H, Q, S]
      ring
    _ = 0 := by rw [q3]; ring

end SeatingArrangements

namespace SeatingArrangements
open PowerSeries

 theorem q9 (k n : ℕ) :
    coeff n ((1+X : PowerSeries ℚ)^k) = (k.choose n : ℚ) := by
  have h : (1+X : PowerSeries ℚ)^k = (((1 : Polynomial ℚ)+Polynomial.X)^k).toPowerSeries := by simp
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

 theorem qg (k : ℕ) : Q^k = X^(3*k)*(1+X)^k := by
  simp [Q, mul_pow, pow_mul]

 theorem q5 (k n : ℕ) (h : n < k) : coeff n (Q^k) = 0 := by
  rw [qg, coeff_X_pow_mul']
  simp [show ¬ 3*k ≤ n by omega]

 theorem q7 (n m : ℕ) (hm : m ≤ n) :
    coeff m (q0.subst Q) =
      ∑ k ∈ Finset.range (n+1), ((k+1).factorial : ℚ) * coeff m (Q^k) := by
  rw [coeff_subst' qd]
  simp only [q0, coeff_mk, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply Finset.mem_range.mpr
  by_contra hn
  have hz := q5 k m (by omega)
  exact hk (by simp [hz])

 theorem q6 (k : ℕ) :
    X*S^2*Q^k = ∑ l : Fin 3, ∑ r : Fin 3,
      X^(1+3*k+l.val+r.val)*(1+X)^k := by
  rw [qg]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
  simp only [S]
  simp only [pow_add, pow_one, pow_zero]
  ring

 theorem q4 (n d k : ℕ) :
    coeff n (X^d*(1+X : PowerSeries ℚ)^k) =
      ∑ j ∈ Finset.range (k+1), if n=d+j then (k.choose j : ℚ) else 0 := by
  rw [coeff_X_pow_mul']
  split
  next h =>
    rw [q9]
    by_cases hj : n-d < k+1
    · rw [Finset.sum_eq_single (n-d)]
      · rw [if_pos (show n=d+(n-d) by omega)]
      · intro b hb hne
        simp [show n ≠ d+b by omega]
      · intro hn
        exact False.elim (hn (Finset.mem_range.mpr hj))
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp only [Nat.cast_zero]
      symm
      apply Finset.sum_eq_zero
      intro j hj'
      simp [show n ≠ d+j by have := Finset.mem_range.mp hj'; omega]
  next h =>
    symm
    apply Finset.sum_eq_zero
    intro j hj
    simp [show n ≠ d+j by omega]

 theorem q2 (n k : ℕ) :
    coeff n (X*S^2*Q^k) = ∑ l : Fin 3, ∑ r : Fin 3,
      ∑ j ∈ Finset.range (k+1), if n=1+3*k+l.val+r.val+j then (k.choose j : ℚ) else 0 := by
  rw [q6]
  simp only [map_sum, q4]

end SeatingArrangements

namespace SeatingArrangements
open PowerSeries

def count (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (k+1).factorial *
    (∑ l : Fin 3, ∑ r : Fin 3, ∑ j ∈ Finset.range (k+1),
      if n=1+3*k+l.val+r.val+j then k.choose j else 0)

theorem qb (n : ℕ) :
    coeff n G = ∑ k ∈ Finset.range (n+1),
      ((k+1).factorial : ℚ) * coeff n (X*S^2*Q^k) := by
  classical
  have htrunc : coeff n G = coeff n
      (X*S^2*(∑ k ∈ Finset.range (n+1), ((k+1).factorial : ℚ) • Q^k)) := by
    rw [G, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [q7 n ij.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega)]
  rw [htrunc, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_smul_comm, map_smul, smul_eq_mul]

theorem qh (n : ℕ) : coeff n G = (count n : ℚ) := by
  classical
  rw [qb, Finset.sum_range_succ]
  have hz : coeff n (X*S^2*Q^n) = 0 := by
    rw [q2]
    apply Finset.sum_eq_zero
    intro l hl
    apply Finset.sum_eq_zero
    intro r hr
    apply Finset.sum_eq_zero
    intro j hj
    simp [show n ≠ 1+3*n+l.val+r.val+j by omega]
  rw [hz, mul_zero, add_zero]
  simp only [count, Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro k hk
  rw [q2]

end SeatingArrangements

namespace SeatingArrangements
open PowerSeries

theorem q1 (f : PowerSeries ℚ) (n d : ℕ) (hd : d ≤ n) (hpos : 1 ≤ d) :
    coeff n (X^d*derivative ℚ f) = coeff (n-(d-1)) f * ((n : ℚ)-d+1) := by
  rw [coeff_X_pow_mul', if_pos hd, coeff_derivative]
  rw [show n-d+1 = n-(d-1) by omega]
  congr 1
  rw [Nat.cast_sub hd]

 theorem qf (n : ℕ) (hn : 9 ≤ n) : coeff n H = 0 := by
  have h : H = (3 : ℚ) • X + (13 : ℚ) • X^2 + (30 : ℚ) • X^3 + (45 : ℚ) • X^4 + (46 : ℚ) • X^5 +
      (33 : ℚ) • X^6 + (15 : ℚ) • X^7 + (4 : ℚ) • X^8 := by
    simp only [H, S, Algebra.smul_def, map_ofNat]
    ring
  rw [h]
  have hs : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 ∧ n ≠ 8 := by omega
  simp [map_add, map_smul, coeff_X, coeff_X_pow, hs.1, hs.2.1, hs.2.2.1,
    hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2]

 theorem q8 (n : ℕ) (hn : 9 ≤ n) :
    3 * (count n : ℤ) =
      -7 * count (n-1) - 7 * count (n-2) + ((n : ℤ)-2) * count (n-3) +
      3 * ((n : ℤ)+1) * count (n-4) + 4 * ((n : ℤ)-1) * count (n-5) +
      3 * ((n : ℤ)-3) * count (n-6) + ((n : ℤ)-4) * count (n-7) := by
  have h := G_ode
  have he : D*derivative ℚ G+E*G+H =
      X^4*derivative ℚ G + (3 : ℚ) • (X^5*derivative ℚ G) + (4 : ℚ) • (X^6*derivative ℚ G) +
      (3 : ℚ) • (X^7*derivative ℚ G) + X^8*derivative ℚ G - (3 : ℚ) • G - (7 : ℚ) • (X*G) -
      (7 : ℚ) • (X^2*G) + X^3*G + (15 : ℚ) • (X^4*G) + (16 : ℚ) • (X^5*G) + (9 : ℚ) • (X^6*G) +
      (3 : ℚ) • (X^7*G) + H := by
    simp only [D, E, Q, S, Algebra.smul_def, map_ofNat]
    ring
  rw [he] at h
  have hc := congrArg (coeff n) h
  have h1 : 1 ≤ n := by omega
  have h2 : 2 ≤ n := by omega
  have h3 : 3 ≤ n := by omega
  have h4 : 4 ≤ n := by omega
  have h5 : 5 ≤ n := by omega
  have h6 : 6 ≤ n := by omega
  have h7 : 7 ≤ n := by omega
  have h8 : 8 ≤ n := by omega
  simp only [map_add, map_sub, map_smul, map_zero, smul_eq_mul,
    q1 G n 4 h4 (by omega), q1 G n 5 h5 (by omega),
    q1 G n 6 h6 (by omega), q1 G n 7 h7 (by omega),
    q1 G n 8 h8 (by omega),
    show (X : PowerSeries ℚ)*G = X^1*G by simp,
    coeff_X_pow_mul', if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_pos h5,
    if_pos h6, if_pos h7, qf n hn, qh] at hc
  norm_num at hc
  have hr : (3 : ℚ) * count n =
      -7 * count (n-1) - 7 * count (n-2) + ((n : ℚ)-2) * count (n-3) +
      3 * ((n : ℚ)+1) * count (n-4) + 4 * ((n : ℚ)-1) * count (n-5) +
      3 * ((n : ℚ)-3) * count (n-6) + ((n : ℚ)-4) * count (n-7) := by
    linear_combination -hc
  exact_mod_cast hr

end SeatingArrangements

theorem OMA.solution : type_of% @OMA.S_oeis_a373783.main := by
  intro n hn
  exact SeatingArrangements.q8 n hn
