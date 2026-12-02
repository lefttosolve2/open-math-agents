import OMAStatements.S_mo_363373
import Mathlib

open Polynomial

/-- A rational `3 × 3` matrix of order dividing `5` is the identity. -/
theorem OMA.ord363373 (N : Matrix (Fin 3) (Fin 3) ℚ) (h5 : N ^ 5 = 1) : N = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hint : IsIntegral ℚ N := Algebra.IsIntegral.isIntegral N
  have hfac : cyclotomic 5 ℚ * (X - 1) = X ^ 5 - 1 := cyclotomic_prime_mul_X_sub_one ℚ 5
  have hirr : Irreducible (cyclotomic 5 ℚ) := cyclotomic.irreducible_rat (by norm_num)
  have hdegc : (cyclotomic 5 ℚ).natDegree = 4 := by
    rw [natDegree_cyclotomic, Nat.totient_prime (by norm_num)]
  have hmin0 : minpoly ℚ N ≠ 0 := minpoly.ne_zero hint
  have hdegm : (minpoly ℚ N).natDegree ≤ 3 := by
    have h1 := natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly N) (Matrix.charpoly_monic N).ne_zero
    rw [Matrix.charpoly_natDegree_eq_dim] at h1
    simpa using h1
  have hnd : ¬ cyclotomic 5 ℚ ∣ minpoly ℚ N := by
    intro hd
    have h1 := natDegree_le_of_dvd hd hmin0
    omega
  have hcop : IsCoprime (cyclotomic 5 ℚ) (minpoly ℚ N) := hirr.coprime_iff_not_dvd.2 hnd
  have hdvd : minpoly ℚ N ∣ (X - 1) * cyclotomic 5 ℚ := by
    rw [mul_comm, hfac]
    apply minpoly.dvd
    simp [h5]
  have hdvd1 : minpoly ℚ N ∣ (X - 1 : ℚ[X]) := hcop.symm.dvd_of_dvd_mul_right hdvd
  obtain ⟨q, hq⟩ := hdvd1
  have h0 := congrArg (aeval N) hq
  rw [map_mul, minpoly.aeval, zero_mul] at h0
  simp at h0
  exact sub_eq_zero.1 h0

theorem OMA.solution : type_of% @OMA.S_mo_363373.main := by
  rintro ⟨f, hf⟩
  obtain ⟨g, hg1, hg5⟩ : ∃ g : alternatingGroup (Fin 5), g ≠ 1 ∧ g ^ 5 = 1 := by
    refine ⟨⟨finRotate 5, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩, ?_, ?_⟩
    · intro h
      have h1 := congrArg Subtype.val h
      exact absurd h1 (by decide)
    · apply Subtype.ext
      show (finRotate 5) ^ 5 = 1
      decide
  have hM5 : (f g) ^ 5 = 1 := by rw [← map_pow, hg5, map_one]
  have hM1 : f g ≠ 1 := fun h => hg1 (hf (h.trans (map_one f).symm))
  have h5 : ((f g : Matrix (Fin 3) (Fin 3) ℤ)) ^ 5 = 1 := by
    have h1 := congrArg Units.val hM5
    simpa using h1
  have hN : ((Int.castRingHom ℚ).mapMatrix (f g : Matrix (Fin 3) (Fin 3) ℤ)) ^ 5 = 1 := by
    rw [← map_pow, h5, map_one]
  have hN1 := OMA.ord363373 _ hN
  have hinj : Function.Injective ((Int.castRingHom ℚ).mapMatrix (m := Fin 3)) := by
    intro A B hAB
    ext i j
    have h1 := congrFun (congrFun hAB i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h1
    have h2 : ((A i j : ℤ) : ℚ) = ((B i j : ℤ) : ℚ) := h1
    exact_mod_cast h2
  have hval : (f g : Matrix (Fin 3) (Fin 3) ℤ) = 1 := hinj (hN1.trans (map_one _).symm)
  exact hM1 (Units.ext hval)
