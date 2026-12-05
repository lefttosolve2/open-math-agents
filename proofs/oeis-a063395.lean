import OMAStatements.S_oeis_a063395
import Mathlib
open PowerSeries OMA.S_oeis_a063395

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  simp [D, ← map_ofNat C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  simp [q]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a063395.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, sq, ← binomialSeries_add,
      show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat]
    simp [← coe_substAlgHom u, substAlgHom_X]
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  let P : ℚ⟦X⟧ := 1 - 10 * X + 9 * X ^ 2
  let B : ℚ⟦X⟧ := 1 - 11 * X + 18 * X ^ 2
  set A := (B + 4 * X * S) * P⁻¹ with e
  have q : -C 8 * D A * X + C 88 * D A * X ^ 2 - C 152 * D A * X ^ 3 + C 72 * D A * X ^ 4 + C 8 * A - C 48 * A * X + C 40 * A * X ^ 2 =
      C 8 - C 48 * X + C 8 * X ^ 2 := mul_left_cancel₀ (a := (-1 + 9 * X : ℚ⟦X⟧)) (fun z => by simpa [map_ofNat] using congrArg constantCoeff z) (by
    have h := o S (4 * X) (A * P - B) (by rw [e, mul_assoc, P.inv_mul_cancel (by simp [P])]; ring)
    simp [s, R, d, P, B] at h
    simp only [map_ofNat]
    linear_combination h)
  have c := congrArg (coeff (k + 3)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination c / 8
