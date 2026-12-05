import OMAStatements.S_oeis_a121320
import Mathlib
open PowerSeries OMA.S_oeis_a121320

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  simp [D, ← map_ofNat C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  simp [q]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a121320.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, sq, ← binomialSeries_add,
      show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat]
    simp [← coe_substAlgHom u, substAlgHom_X]
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  let P : ℚ⟦X⟧ := 2 - 10 * X + 6 * X ^ 2 + 8 * X ^ 3
  let B : ℚ⟦X⟧ := X ^ 2 - 4 * X ^ 3
  set A := (B + X ^ 2 * S) * P⁻¹ with e
  have q : -C 4 * D A * X + C 20 * D A * X ^ 2 - C 12 * D A * X ^ 3 - C 16 * D A * X ^ 4 + C 8 * A - C 28 * A * X + C 8 * A * X ^ 2 - C 8 * A * X ^ 3 =
      C 4 * X ^ 3 := mul_left_cancel₀ (a := (-C 1 * X + C 4 * X ^ 2 : ℚ⟦X⟧)) (fun z => by simpa [coeff_C_mul, coeff_X_pow] using congrArg (coeff 1) z) (by
    have h := o S (X ^ 2) (A * P - B) (by
      rw [e, mul_assoc, P.inv_mul_cancel (by simp [P, map_ofNat])]; ring)
    simp [s, R, d, P, B] at h
    simp only [map_ofNat, map_one]
    linear_combination h)
  have c := congrArg (coeff (k + 4)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination c / 4
