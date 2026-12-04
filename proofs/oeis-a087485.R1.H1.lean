import OMAReductions.R_oeis_a087485_R1

-- Step oeis-a087485.R1.H1: hypothesis H1 of reduction oeis-a087485.R1
-- Credit: @ehsanmok

open OMA.S_oeis_a087485

theorem OMA.solution : OMA.R_oeis_a087485_R1.H1 := by
  intro x p q hp hq hpq hxp hxq
  dsimp only
  intro hD
  have hs : ∀ n, sigma n = ArithmeticFunction.sigma 1 n := fun n => by
    simp [sigma, ArithmeticFunction.sigma_one_apply]
  have hpq' : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have key : sigma (x*p*q) = sigma x * (p+1) * (q+1) := by
    have e1 : sigma p = p + 1 := by
      unfold sigma; rw [Nat.Prime.sum_divisors hp]
    have e2 : sigma q = q + 1 := by
      unfold sigma; rw [Nat.Prime.sum_divisors hq]
    rw [← e1, ← e2, hs, hs, hs, hs]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.mul_left hxq hpq'),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hxp]
  rw [key]
  have hD0 : (2*(x:ℤ) - (sigma x : ℤ)) ≠ 0 := ne_of_gt hD
  have e : ((2*(x:ℤ) - sigma x)*p - sigma x)*((2*(x:ℤ) - sigma x)*q - sigma x)
      - (2*(x:ℤ)*sigma x + 6*(2*(x:ℤ) - sigma x))
      = (2*(x:ℤ) - sigma x) * (((2*(x*p*q) : ℕ) : ℤ) - ((sigma x*(p+1)*(q+1) + 6 : ℕ) : ℤ)) := by
    push_cast; ring
  constructor
  · intro h
    rw [h, sub_self, mul_zero, sub_eq_zero] at e
    exact e
  · intro h
    rw [h, sub_self, eq_comm, mul_eq_zero] at e
    rcases e with e | e
    · exact absurd e hD0
    · exact_mod_cast sub_eq_zero.mp e
