import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A dyadic exponential return law cannot satisfy an eventual linear recurrence.

For a fixed finite coefficient vector the dyadic exponents are commensurate. The
recurrence therefore gives a polynomial with infinitely many different real roots.
Its monomials have distinct degrees, so all the original coefficients vanish. -/

namespace InfoTheory.Solutions.FSC

open scoped BigOperators Polynomial

private theorem dyadic_exp_shift (c : ℝ) (n m i : ℕ) (hi : i ≤ m) :
    Real.exp (-c * (1 / 2 : ℝ) ^ (n + m)) ^ (2 ^ (m - i)) =
      Real.exp (-c * (1 / 2 : ℝ) ^ (n + i)) := by
  rw [← Real.exp_nat_mul]
  congr 1
  have hnm : n + m = (n + i) + (m - i) := by omega
  rw [hnm, pow_add _ (n + i) (m - i)]
  push_cast
  have hcancel : (2 : ℝ) ^ (m - i) * (1 / 2 : ℝ) ^ (m - i) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = (-c * (1 / 2 : ℝ) ^ (n + i)) *
        ((2 : ℝ) ^ (m - i) * (1 / 2 : ℝ) ^ (m - i)) := by ring
    _ = _ := by rw [hcancel, mul_one]

/-- Every constant-coefficient real recurrence, even one valid only after `N`,
has zero coefficients for the sequence `K * a^n * exp (-c * (1/2)^n)`. -/
theorem nonrecurrence {m : ℕ} {K a c : ℝ} (hK : 0 < K) (ha : 0 < a) (hc : 0 < c)
    (u : Fin m → ℝ) (N : ℕ)
    (h : ∀ n, N ≤ n → ∑ i : Fin m, u i *
      (K * a ^ (n + i.val) * Real.exp (-c * (1 / 2 : ℝ) ^ (n + i.val))) = 0) :
    ∀ i, u i = 0 := by
  classical
  let d (i : Fin m) : ℕ := 2 ^ (m - i.val)
  let p : ℝ[X] := ∑ i : Fin m, Polynomial.monomial (d i) (u i * a ^ i.val)
  let t (k : ℕ) : ℝ := Real.exp (-c * (1 / 2 : ℝ) ^ (N + k + m))
  have ht : StrictMono t := by
    intro k l hkl
    apply Real.exp_strictMono
    apply mul_lt_mul_of_neg_left _ (neg_lt_zero.mpr hc)
    exact pow_right_strictAnti₀ (by norm_num) (by norm_num)
      (show N + k + m < N + l + m by omega)
  have hroot (k : ℕ) : p.IsRoot (t k) := by
    have hmul : (K * a ^ (N + k)) * (p.eval (t k)) = 0 := by
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.mul_sum]
      calc
        _ = ∑ i : Fin m, u i * (K * a ^ ((N + k) + i.val) *
          Real.exp (-c * (1 / 2 : ℝ) ^ ((N + k) + i.val))) := by
            apply Finset.sum_congr rfl
            intro i _
            dsimp only [t, d]
            rw [dyadic_exp_shift c (N + k) m i.val i.isLt.le, pow_add a (N + k) i.val]
            ring
        _ = 0 := h (N + k) (by omega)
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective ht.injective).mono
    rintro _ ⟨k, rfl⟩
    exact hroot k
  have hpow : StrictMono (fun n : ℕ => (2 : ℕ) ^ n) := pow_right_strictMono₀ (by decide)
  have hd : Function.Injective d := by
    intro i j hij
    have he : m - i.val = m - j.val := hpow.injective hij
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    omega
  intro i
  have hcoeff : p.coeff (d i) = u i * a ^ i.val := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, hd.eq_iff]
    simp
  rw [hp, Polynomial.coeff_zero] at hcoeff
  exact (mul_eq_zero.mp hcoeff.symm).resolve_right (by positivity)

end InfoTheory.Solutions.FSC
