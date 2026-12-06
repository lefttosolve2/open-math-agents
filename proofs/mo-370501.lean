import OMAStatements.S_mo_370501

/-!
Proof of `OMA.S_mo_370501.main` using Mathlib's formal power series reversion `PowerSeries.substInv`.
-/

open PowerSeries
open scoped PowerSeries BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_370501.main := by
  intro γ
  let P : ℝ⟦X⟧ := OMA.S_mo_370501.reciprocalExpansion γ
  let T : ℝ⟦X⟧ := OMA.S_mo_370501.tail γ
  let U : ℝ⟦X⟧ := 1 + X ^ 2 * T
  have hX_mul : ∀ (f : ℝ⟦X⟧) (n : ℕ), coeff (n + 1) (X * f) = coeff n f := by
    intro f n
    rw [coeff_mul, Finset.sum_eq_single (1, n)]
    · simp
    · intro p hp hne
      have hp' : p.1 + p.2 = n + 1 := by simpa using hp
      have hp1 : p.1 ≠ 1 := by
        intro h1
        apply hne
        ext <;> omega
      simp [coeff_X, hp1]
    · intro hmem
      exfalso
      apply hmem
      simp [add_comm]
  have hU0 : constantCoeff U = 1 := by
    simp [U]
  have hU1 : coeff 1 U = 0 := by
    have hx : coeff 1 (X ^ 2 * T) = 0 := by
      rw [pow_two, mul_assoc, show (1 : ℕ) = 0 + 1 by rfl, hX_mul, coeff_zero_eq_constantCoeff]
      simp
    simp [U, hx]
  have hUinv_mul : U * U⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp [hU0]
  have hUinv0 : constantCoeff U⁻¹ = 1 := by
    simp [hU0]
  have hUinv1 : coeff 1 U⁻¹ = 0 := by
    have h1 := congrArg (coeff 1) hUinv_mul
    rw [coeff_one_mul, hU0, hU1, hUinv0] at h1
    simpa using h1
  have hP0 : constantCoeff P = 0 := by
    change constantCoeff (X * U⁻¹) = 0
    simp
  have hP1 : coeff 1 P = 1 := by
    change coeff (0 + 1) (X * U⁻¹) = 1
    rw [hX_mul, coeff_zero_eq_constantCoeff, hUinv0]
  have hP2 : coeff 2 P = 0 := by
    change coeff (1 + 1) (X * U⁻¹) = 0
    rw [hX_mul, hUinv1]
  let _instInv : Invertible (coeff 1 P) := ⟨1, by simp [hP1], by simp [hP1]⟩
  have hinv_one : ⅟(coeff 1 P) = 1 := rfl
  let Q : ℝ⟦X⟧ := P.substInv
  have hQ0 : Q.coeff 0 = 0 := by
    rw [coeff_zero_eq_constantCoeff]
    exact constantCoeff_substInv P
  have hQ1 : Q.coeff 1 = 1 := by
    dsimp [Q]
    rw [coeff_one_substInv, hinv_one]
  have hQrec : ∀ n : ℕ, Q.coeff (n + 2) =
      -coeff (n + 2) (P.subst (∑ i : Fin (n + 2), C (Q.coeff i.val) * X ^ i.val)) := by
    intro n
    have hq_eq : ∀ k, Q.coeff k = P.substInvFun k := by
      intro k
      dsimp [Q]
      rw [PowerSeries.substInv.eq_1, coeff_mk]
    have hsum_eq :
        (∑ i : Fin (n + 2), C (P.substInvFun i.val) * X ^ i.val) =
          ∑ i : Fin (n + 2), C (Q.coeff i.val) * X ^ i.val :=
      Finset.sum_congr rfl fun i _ => by rw [hq_eq i.val]
    rw [hq_eq (n + 2)]
    rw [show n + 2 = (n + 1).succ by rfl]
    rw [PowerSeries.substInvFun.eq_3 P (n + 1) (Nat.succ_ne_zero n)]
    rw [hinv_one, neg_mul, one_mul, hsum_eq]
  have hQ2 : Q.coeff 2 = 0 := by
    have h0 := hQrec 0
    have hsum : (∑ i : Fin 2, C (Q.coeff i.val) * X ^ i.val) = X := by
      rw [Fin.sum_univ_two]
      simp [hQ0, hQ1]
    rw [hsum, X_subst] at h0
    simpa [hP2] using h0
  refine ⟨Q, ?_, ?_, hQ0, hQ1, hQ2, hQrec⟩
  · exact subst_substInv_right P hP0
  · exact subst_substInv_left P hP0
