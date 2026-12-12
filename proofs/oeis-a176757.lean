import OMAStatements.S_oeis_a176757

/-! Adapt the list coefficient lemmas on main. Separate out the initial term and represent the constant correction by a geometric series. This gives the quadratic equation after a single multiplication by 1-X.
Based on the earlier proof in the Left to Solve repository. -/
open PowerSeries

namespace OMA.QuadraticConvolution

open OMA.S_oeis_a176757

private theorem list_length (n : ℕ) : (aList n).length = n + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih₀ ih₁ =>
    rw [aList, List.length_append, ih₁]
    rfl

private theorem list_coeff (n k : ℕ) (hk : k ≤ n) : (aList n).getD k 0 = a k := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | one => interval_cases k <;> rfl
  | more n ih₀ ih₁ =>
    by_cases he : k = n + 2
    · subst k
      rfl
    rw [aList, List.getD_append _ _ _ _ (by rw [list_length]; omega)]
    exact ih₁ (by omega)

private theorem convolution (n : ℕ) :
    a (n+2) = (∑ i ∈ Finset.range (n+2), a i * a (n+1-i)) - 2 := by
  unfold a
  rw [aList, List.getD_append_right _ _ _ _ (by rw [list_length])]
  rw [list_length, Nat.sub_self]
  simp only [List.getD_cons_zero]
  change (∑ i ∈ Finset.range (n+2), (aList (n+1)).getD i 0 *
      (aList (n+1)).getD (n+1-i) 0) - 2 = _
  apply congrArg (fun z : ℤ => z - 2)
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [list_coeff _ _ (by omega), list_coeff _ _ (by omega)]
  rfl

private def A : ℤ⟦X⟧ := mk a
private def T : ℤ⟦X⟧ := mk fun _ => -2

private theorem series_eq :
    A = 1 + 4*X + X*(A*A) + X^2*T ∧ T = -2 + X*T := by
  have h : a 0 = 1 := by decide
  have h' : a 1 = 5 := by decide
  constructor <;> ext (_|_|n) <;>
    simp [← map_ofNat C, -eq_intCast, A, T, h, h', convolution,
      coeff_X_pow_mul', coeff_mul _ (mk a), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;> ring

private theorem differential :
    (1 - 6*X - 7*X^2 + 36*X^3 - 24*X^4) * (d⁄dX ℤ (X*A)) +
      (2*X + 12*X^2 - 42*X^3 + 24*X^4)*A = 1 + 6*X - 21*X^2 + 12*X^3 := by
  let P : ℤ⟦X⟧ := 1-X
  let B : ℤ⟦X⟧ := 1-2*X*A
  let D : ℤ⟦X⟧ := 1 - 5*X - 12*X^2 + 24*X^3
  let U : ℤ⟦X⟧ := 1 + 6*X - 21*X^2 + 12*X^3
  let F : ℤ⟦X⟧ := d⁄dX ℤ (X*A)
  have hAE : P*A = (1 - 3*X)+(6 : ℤ⟦X⟧)*X*P+X*P*A^2 := by
    dsimp [P]
    obtain ⟨q,t⟩ := series_eq
    linear_combination (1-X)*q + X^2*t
  have hD : P*B^2 = D := by
    calc
      P*B^2 = P - 4*X*(P*A) + 4*X^2*P*A^2 := by dsimp [B]; ring
      _ = D := by rw [hAE]; dsimp [P,D]; ring
  have hb : d⁄dX ℤ B = -2*F := by
    dsimp [B,F]
    rw [show 2*X*A = 2*(X*A) by ring, map_sub, derivative_one, Derivation.leibniz]
    have hzero : d⁄dX ℤ (2 : ℤ⟦X⟧) = 0 := Derivation.map_natCast _ 2
    simp [smul_eq_mul, hzero]
  have hdB : (-1)*B^2 - 4*P*B*F = d⁄dX ℤ D := by
    have hh := congrArg (fun Y => d⁄dX ℤ Y) hD
    have hp : d⁄dX ℤ P = -1 := by simp [P]
    rw [Derivation.leibniz, hp, derivative_pow, hb] at hh
    simp only [smul_eq_mul] at hh
    linear_combination hh
  have hdD : P*(d⁄dX ℤ D)+1*D = -4*U := by
    dsimp [P,D,U]
    have hd5 : d⁄dX ℤ (5 : ℤ⟦X⟧) = 0 := Derivation.map_natCast _ 5
    have hd12 : d⁄dX ℤ (12 : ℤ⟦X⟧) = 0 := Derivation.map_natCast _ 12
    have hd24 : d⁄dX ℤ (24 : ℤ⟦X⟧) = 0 := Derivation.map_natCast _ 24
    simp [Derivation.leibniz, smul_eq_mul, hd5, hd12, hd24]
    ring
  have hK : 4*(P^2*B*F-U) = 0 := by
    linear_combination -P*hdB - 1*hD - hdD
  have hFour : (4 : ℤ⟦X⟧) ≠ 0 := by
    intro hz
    have hc := congrArg (constantCoeff (R := ℤ)) hz
    have hfour : constantCoeff (4 : ℤ⟦X⟧) = 4 := map_natCast (constantCoeff (R := ℤ)) 4
    rw [hfour, map_zero] at hc
    omega
  have hK' : P^2*B*F = U :=
    sub_eq_zero.mp ((mul_eq_zero.mp hK).resolve_left hFour)
  have hFinal : (D*P)*F = U*B := by
    linear_combination B*hK' - P*F*hD
  calc
    _ = (D*P)*F + (2*X*U)*A := by dsimp [D,P,F,U]; ring
    _ = _ := by rw [hFinal]; dsimp [B,U]; ring

end OMA.QuadraticConvolution

open OMA.S_oeis_a176757 OMA.QuadraticConvolution in

theorem OMA.solution : type_of% @OMA.S_oeis_a176757.main := by
  intro n hn
  have h₀ : n ≠ 0 := by omega
  have h₁ : n ≠ 1 := by omega
  have h₂ : n ≠ 2 := by omega
  have h₃ : n ≠ 3 := by omega
  have hj (j : ℕ) (hj' : j ≤ n) (f : ℤ⟦X⟧) :
      coeff n (X^j * f) = coeff (n-j) f := by simp [coeff_X_pow_mul', hj']
  have hX (f : ℤ⟦X⟧) : coeff n (X * f) = coeff (n-1) f := by
    simpa using hj 1 (by omega) f
  have hcoef (m : ℕ) : coeff m (d⁄dX ℤ (X*A)) = (a m : ℤ)*(m+1) := by
    simp only [coeff_derivative, coeff_succ_X_mul, A, coeff_mk]
  have heq := congrArg (coeff (R := ℤ) n) differential
  rw [show (2 : ℤ⟦X⟧) = C 2 by simp,
    show (6 : ℤ⟦X⟧) = C 6 by simp,
    show (7 : ℤ⟦X⟧) = C 7 by simp,
    show (12 : ℤ⟦X⟧) = C 12 by simp,
    show (21 : ℤ⟦X⟧) = C 21 by simp,
    show (24 : ℤ⟦X⟧) = C 24 by simp,
    show (36 : ℤ⟦X⟧) = C 36 by simp,
    show (42 : ℤ⟦X⟧) = C 42 by simp] at heq
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul, hX,
    hj 2 (by omega), hj 3 (by omega), hj 4 hn, coeff_one, coeff_X,
    coeff_X_pow, if_neg h₀, if_neg h₁, if_neg h₂, if_neg h₃,
    hcoef, mul_zero, add_zero, sub_zero] at heq
  simp only [A, coeff_mk] at heq
  push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub hn] at heq
  linear_combination heq
