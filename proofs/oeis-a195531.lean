import OMAStatements.S_oeis_a195531

open OMA.S_oeis_a195531 PowerSeries

private theorem be (k : ℕ) : b (2*k) = evenHyp (evenConvergent k) := by simp [b]

private theorem bo (k : ℕ) : b (2*k+1) = oddHyp (evenConvergent k) := by
  simp [b, show (2*k+1)/2=k by omega]

private theorem br (n : ℕ) : b (n+3)=3*b (n+2)+3*b (n+1)-b n := by
  by_cases h : n%2=0
  · obtain ⟨k,rfl⟩ : ∃ k, n=2*k := ⟨n/2, by omega⟩
    rw [show 2*k+3=2*(k+1)+1 by omega, show 2*k+2=2*(k+1) by omega,
      bo, be, bo, be]
    simp [evenConvergent, stride, evenHyp, oddHyp] <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, n=2*k+1 := ⟨n/2, by omega⟩
    rw [show 2*k+1+3=2*(k+2) by omega, show 2*k+1+2=2*(k+1)+1 by omega,
      show 2*k+1+1=2*(k+1) by omega, be, bo, be, bo]
    simp [evenConvergent, stride, evenHyp, oddHyp] <;> ring

private theorem ar (n : ℕ) : a (n+4)=3*a (n+3)+3*a (n+2)-a (n+1) := by
  simpa [a, Nat.add_assoc] using br n

theorem OMA.solution : type_of% @OMA.S_oeis_a195531.main := by
  refine ⟨ar, ?_⟩
  calc
    (((1-3*X-3*X^2+X^3)*mk a : ℤ⟦X⟧)) =
      mk a - C (3:ℤ)*(X^1*mk a) -
      C (3:ℤ)*(X^2*mk a) + X^3*mk a := by simp; ring
    _ = ((C (5:ℤ)*X)+(C (2:ℤ)*X^2)-X^3 : ℤ⟦X⟧) := by
      apply PowerSeries.ext
      intro n
      simp only [map_add, map_sub, PowerSeries.coeff_mk]
      simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, PowerSeries.coeff_X]
      by_cases h : n<4
      · interval_cases n <;> norm_num [a,b,evenConvergent,stride,evenHyp,oddHyp]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
        rw [show 4+k=k+4 by omega]
        have hr := ar k
        simp [show k+4 ≠ 1 by omega, show k+4 ≠ 2 by omega, show k+4 ≠ 3 by omega,
          show 1 ≤ k+4 by omega, show 2 ≤ k+4 by omega, show 3 ≤ k+4 by omega] <;> omega
    _ = X*(5+2*X-X^2) := by simp; ring
