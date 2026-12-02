import OMAStatements.S_mo_235933
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235933.main) := by
  rintro ⟨I, hI, ⟨e⟩⟩
  obtain ⟨i⟩ : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact not_countable (α := I) inferInstance
  let A := MvPolynomial I (AlgebraicClosure ℚ)
  let K := FractionRing A
  have : IsAlgClosed K := IsAlgClosed.of_ringEquiv ℂ K e
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (algebraMap A K (MvPolynomial.X i))
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective A z
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hqK : algebraMap A K q ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hq0
  have key : algebraMap A K (MvPolynomial.X i * (q * q)) = algebraMap A K (p * p) := by
    rw [map_mul, map_mul, map_mul, hz]
    rw [div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero hqK hqK)]
  have key2 := IsFractionRing.injective A K key
  have hX : (MvPolynomial.X i : A) ≠ 0 := MvPolynomial.X_ne_zero i
  have hqq : q * q ≠ 0 := mul_ne_zero hq0 hq0
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at key2
    rcases key2 with h | h
    · exact hX h
    · exact hq0 h
  have d1 := congrArg MvPolynomial.totalDegree key2
  rw [MvPolynomial.totalDegree_mul_of_isDomain hX hqq,
    MvPolynomial.totalDegree_mul_of_isDomain hq0 hq0,
    MvPolynomial.totalDegree_mul_of_isDomain hp0 hp0, MvPolynomial.totalDegree_X] at d1
  omega
