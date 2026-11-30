import OMAStatements.S_mo_454235

open Matrix
open scoped ComplexOrder

private theorem rankOneFactor {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hp : P.PosSemidef) (hr : P.rank ≤ 1) :
    ∃ u : Fin n → ℂ, P = vecMulVec (star u) u := by
  classical
  let hH := hp.isHermitian
  let eigs := hH.eigenvalues
  let E : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
  have hspec : P = E * diagonal (fun j => (eigs j : ℂ)) * Eᴴ := by
    simpa [E, eigs, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  by_cases hz : ∃ j, eigs j ≠ 0
  · obtain ⟨j, hj⟩ := hz
    have hc : Fintype.card {k // eigs k ≠ 0} ≤ 1 := by
      rw [← hH.rank_eq_card_non_zero_eigs]
      exact hr
    have hzero (k : Fin n) (hkj : k ≠ j) : eigs k = 0 := by
      by_contra hk
      exact hkj (congrArg Subtype.val ((Fintype.card_le_one_iff.mp hc) ⟨k, hk⟩ ⟨j, hj⟩))
    let s := Real.sqrt (eigs j)
    have hs : s ^ 2 = eigs j := Real.sq_sqrt (hp.eigenvalues_nonneg j)
    refine ⟨fun k => (s : ℂ) * star (E k j), ?_⟩
    have hsreal : star (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
    rw [hspec]
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      star_mul, hsreal, star_star]
    rw [Finset.sum_eq_single j]
    · have hsc : (s : ℂ) ^ 2 = (eigs j : ℂ) := by exact_mod_cast hs
      rw [← hsc]
      ring
    · intro k _ hk
      simp [hzero k hk]
    · simp
  · push_neg at hz
    refine ⟨0, ?_⟩
    rw [hspec]
    simp [hz]

private theorem rowSum {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, vecMulVec (star (U i)) (U i) = Uᴴ * U := by
  ext a b
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

theorem OMA.solution : type_of% @OMA.S_mo_454235.main := by
  intro n A
  constructor
  · rintro ⟨U, hU, hu⟩
    refine ⟨fun i => vecMulVec (star (U i)) (U i), fun i => ?_, (rowSum U).trans hU⟩
    refine ⟨posSemidef_vecMulVec_star_self (U i), rank_vecMulVec_le _ _, ?_⟩
    rw [vecMulVec_mul, hu i]
    simp
  · rintro ⟨P, hP, hsum⟩
    choose rows hrows using fun i => rankOneFactor (hP i).1 (hP i).2.1
    let U : Matrix (Fin n) (Fin n) ℂ := rows
    refine ⟨U, ?_, fun i => ?_⟩
    · rw [← rowSum]
      simpa only [U, ← hrows] using hsum
    · have ha := (hP i).2.2
      rw [hrows i, vecMulVec_mul, vecMulVec_eq_zero] at ha
      rcases ha with h | h
      · have hz : rows i = 0 := star_injective (by simpa using h)
        change rows i ᵥ* A i = 0
        simp [hz]
      · exact h
