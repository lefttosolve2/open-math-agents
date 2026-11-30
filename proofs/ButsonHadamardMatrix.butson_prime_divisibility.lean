import FormalConjectures.Wikipedia.ButsonHadamardMatrix

open Polynomial

namespace ButsonHadamardMatrix

theorem solution {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (hex : ∃ M, IsButsonHadamard (n := n) p M) :
    p ∣ n := by
  obtain ⟨M, hk, hpow, horth⟩ := hex
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p) with hζdef
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hsum : ∑ j, M i0 j * star (M i1 j) = 0 := by
    have := congr_fun (congr_fun horth i0) i1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hne] using this
  have hz : ∀ j, ∃ a : ℕ, ζ ^ a = M i0 j * star (M i1 j) := by
    intro j
    have : (M i0 j * star (M i1 j)) ^ p = 1 := by
      rw [mul_pow, ← star_pow, hpow, hpow, star_one, mul_one]
    obtain ⟨a, _, ha⟩ := hζ.eq_pow_of_pow_eq_one this
    exact ⟨a, ha⟩
  choose a ha using hz
  let Q : ℤ[X] := ∑ j : Fin n, X ^ a j
  have hQ : aeval ζ Q = 0 := by
    simp only [Q, map_sum, map_pow, aeval_X, ha]
    exact hsum
  have hint : IsIntegral ℤ ζ := hζ.isIntegral hp.pos
  have hdvd : cyclotomic p ℤ ∣ Q := by
    rw [cyclotomic_eq_minpoly hζ hp.pos]
    exact minpoly.isIntegrallyClosed_dvd hint hQ
  obtain ⟨R, hR⟩ := hdvd
  have h1 : (n : ℤ) = p * R.eval 1 := by
    have := congr_arg (eval 1) hR
    simpa [Q, eval_finsetSum, eval_one_cyclotomic_prime] using this
  exact Int.natCast_dvd_natCast.mp ⟨_, h1⟩

end ButsonHadamardMatrix

theorem OMA.solution : type_of% @ButsonHadamardMatrix.butson_prime_divisibility := @ButsonHadamardMatrix.solution
