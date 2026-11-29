import OMAStatements.S_oeis_a073133

namespace OMA.S_oeis_a073133

open PowerSeries

lemma cc_minus (c : ℚ⟦X⟧) (A : ℚ⟦X⟧) : constantCoeff (1 - c * X * A) ≠ 0 := by
  simp

lemma cc_plus (c : ℚ⟦X⟧) (A : ℚ⟦X⟧) : constantCoeff (1 + c * X * A) ≠ 0 := by
  simp

lemma invert_iter (A : ℚ⟦X⟧) (n : ℕ) :
    invert^[n] A = A * (1 - (n : ℚ⟦X⟧) * X * A)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold invert
    have h1 : (1 - (n : ℚ⟦X⟧) * X * A)⁻¹ * (1 - (n : ℚ⟦X⟧) * X * A) = 1 :=
      PowerSeries.inv_mul_cancel _ (cc_minus _ _)
    have h2 : (1 - ((n + 1 : ℕ) : ℚ⟦X⟧) * X * A)⁻¹ * (1 - ((n + 1 : ℕ) : ℚ⟦X⟧) * X * A) = 1 :=
      PowerSeries.inv_mul_cancel _ (cc_minus _ _)
    have hE : constantCoeff (1 - X * (A * (1 - (n : ℚ⟦X⟧) * X * A)⁻¹)) ≠ 0 := by simp
    symm
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hE, PowerSeries.eq_mul_inv_iff_mul_eq (cc_minus _ _)]
    push_cast at h2 ⊢
    linear_combination
      (-A * (1 - ((n : ℚ⟦X⟧) + 1) * X * A)⁻¹ * X * A) * h1 + A * h2

lemma inverti_iter (A : ℚ⟦X⟧) (n : ℕ) :
    inverti^[n] A = A * (1 + (n : ℚ⟦X⟧) * X * A)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold inverti
    have h1 : (1 + (n : ℚ⟦X⟧) * X * A)⁻¹ * (1 + (n : ℚ⟦X⟧) * X * A) = 1 :=
      PowerSeries.inv_mul_cancel _ (cc_plus _ _)
    have h2 : (1 + ((n + 1 : ℕ) : ℚ⟦X⟧) * X * A)⁻¹ * (1 + ((n + 1 : ℕ) : ℚ⟦X⟧) * X * A) = 1 :=
      PowerSeries.inv_mul_cancel _ (cc_plus _ _)
    have hE : constantCoeff (1 + X * (A * (1 + (n : ℚ⟦X⟧) * X * A)⁻¹)) ≠ 0 := by simp
    symm
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hE, PowerSeries.eq_mul_inv_iff_mul_eq (cc_plus _ _)]
    push_cast at h2 ⊢
    linear_combination
      (A * (1 + ((n : ℚ⟦X⟧) + 1) * X * A)⁻¹ * X * A) * h1 + A * h2

lemma rescale_aerated (a : ℕ → ℚ) (h : ∀ k : ℕ, a (2 * k + 1) = 0) :
    rescale (-1 : ℚ) (mk a) = mk a := by
  ext k
  rw [coeff_rescale, coeff_mk]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [pow_mul]; simp
  · rw [h m]; simp

theorem main_proof : ∀ a : ℕ → ℚ, a 0 = 1 → (∀ k : ℕ, a (2 * k + 1) = 0) →
    (∀ k : ℕ, 0 < a (2 * k)) →
    ∀ n : ℕ,
      (∀ k : ℕ, coeff k (inverti^[n] (mk a)) = (-1) ^ k * coeff k (invert^[n] (mk a))) ∧
      invert^[2 * n] (inverti^[n] (mk a)) = invert^[n] (mk a) := by
  intro a _ hodd _ n
  have hr := rescale_aerated a hodd
  set A : ℚ⟦X⟧ := mk a with hA
  have hm : (1 - (n : ℚ⟦X⟧) * X * A)⁻¹ * (1 - (n : ℚ⟦X⟧) * X * A) = 1 :=
    PowerSeries.inv_mul_cancel _ (cc_minus _ _)
  have hp : (1 + (n : ℚ⟦X⟧) * X * A)⁻¹ * (1 + (n : ℚ⟦X⟧) * X * A) = 1 :=
    PowerSeries.inv_mul_cancel _ (cc_plus _ _)
  constructor
  · have key : inverti^[n] A = rescale (-1 : ℚ) (invert^[n] A) := by
      rw [inverti_iter, invert_iter]
      symm
      rw [PowerSeries.eq_mul_inv_iff_mul_eq (cc_plus _ _)]
      have h := congrArg (rescale (-1 : ℚ)) (show A * (1 - (n : ℚ⟦X⟧) * X * A)⁻¹
        * (1 - (n : ℚ⟦X⟧) * X * A) = A by rw [mul_assoc, hm, mul_one])
      rw [map_mul, hr] at h
      have hD : rescale (-1 : ℚ) (1 - (n : ℚ⟦X⟧) * X * A) = 1 + (n : ℚ⟦X⟧) * X * A := by
        rw [map_sub, map_mul, map_mul, map_one, map_natCast, rescale_X, hr]
        simp only [map_neg, map_one]
        ring
      rw [hD] at h
      exact h
    intro k
    rw [key, coeff_rescale]
  · rw [invert_iter, inverti_iter, invert_iter]
    have hE : constantCoeff (1 - ((2 * n : ℕ) : ℚ⟦X⟧) * X * (A * (1 + (n : ℚ⟦X⟧) * X * A)⁻¹)) ≠ 0 := by
      simp
    symm
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hE, PowerSeries.eq_mul_inv_iff_mul_eq (cc_plus _ _)]
    push_cast
    linear_combination
      (-A * (1 - (n : ℚ⟦X⟧) * X * A)⁻¹ * 2 * (n : ℚ⟦X⟧) * X * A) * hp + A * hm

end OMA.S_oeis_a073133

theorem OMA.solution : type_of% @OMA.S_oeis_a073133.main := OMA.S_oeis_a073133.main_proof
