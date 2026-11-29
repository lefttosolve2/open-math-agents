import OMAStatements.S_oeis_a073133

/-!
# Proof of OEIS A073133 (Adamson reflection principle for INVERT and INVERTi)

We prove Adamson's reflection principle for iterates of the INVERT and INVERTi transforms on
formal power series over `ℚ`.

For any `A : ℚ⟦X⟧`, both `1 - X * A` and `1 + X * A` have constant coefficient `1` and are
therefore units in `ℚ⟦X⟧`. Direct algebra shows `invert (inverti A) = A`, from which
`invert^[2 * n] (inverti^[n] A) = invert^[n] A` follows immediately by induction on `n`.
Moreover, the sign-alternating ring endomorphism `PowerSeries.rescale (-1 : ℚ)` intertwines
`invert` and `inverti`, and fixes `mk a` whenever `a (2 * k + 1) = 0` for all `k`.
-/

namespace OMA.S_oeis_a073133

open PowerSeries

private lemma mul_inv_of_constantCoeff_eq_one (F : ℚ⟦X⟧) (hF : constantCoeff F = 1) :
    F * F⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel F (by rw [hF]; exact one_ne_zero)

private lemma invert_inverti (A : ℚ⟦X⟧) : invert (inverti A) = A := by
  unfold invert inverti
  set u : ℚ⟦X⟧ := 1 + X * A
  set v : ℚ⟦X⟧ := 1 - X * (A * u⁻¹)
  have hu : u * u⁻¹ = 1 := mul_inv_of_constantCoeff_eq_one u (by simp [u])
  have hv : v * v⁻¹ = 1 := mul_inv_of_constantCoeff_eq_one v (by simp [v])
  have huv : u * v = 1 := by
    calc u * v = u - X * A * (u * u⁻¹) := by dsimp [u, v]; ring
      _ = u - X * A * 1 := by rw [hu]
      _ = 1 := by dsimp [u]; ring
  have hvinv : v⁻¹ = u := by
    calc v⁻¹ = 1 * v⁻¹ := (one_mul _).symm
      _ = (u * v) * v⁻¹ := by rw [huv]
      _ = u * (v * v⁻¹) := mul_assoc _ _ _
      _ = u * 1 := by rw [hv]
      _ = u := mul_one _
  rw [hvinv]
  calc A * u⁻¹ * u = A * (u * u⁻¹) := by ring
    _ = A * 1 := by rw [hu]
    _ = A := mul_one _

private lemma invert_iterate_inverti_iterate (n : ℕ) (A : ℚ⟦X⟧) :
    invert^[n] (inverti^[n] A) = A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', invert_inverti, ih]

private lemma rescale_neg_one_inv (F : ℚ⟦X⟧) (hF : constantCoeff F = 1) :
    rescale (-1 : ℚ) F⁻¹ = (rescale (-1 : ℚ) F)⁻¹ := by
  have hσF : constantCoeff (rescale (-1 : ℚ) F) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hF]
  have h1 : rescale (-1 : ℚ) F * rescale (-1 : ℚ) F⁻¹ = 1 := by
    rw [← map_mul, mul_inv_of_constantCoeff_eq_one F hF, map_one]
  have h2 : rescale (-1 : ℚ) F * (rescale (-1 : ℚ) F)⁻¹ = 1 :=
    mul_inv_of_constantCoeff_eq_one _ hσF
  calc rescale (-1 : ℚ) F⁻¹ = 1 * rescale (-1 : ℚ) F⁻¹ := (one_mul _).symm
    _ = ((rescale (-1 : ℚ) F)⁻¹ * rescale (-1 : ℚ) F) * rescale (-1 : ℚ) F⁻¹ := by
        rw [mul_comm (rescale (-1 : ℚ) F)⁻¹, h2]
    _ = (rescale (-1 : ℚ) F)⁻¹ * (rescale (-1 : ℚ) F * rescale (-1 : ℚ) F⁻¹) := mul_assoc _ _ _
    _ = (rescale (-1 : ℚ) F)⁻¹ * 1 := by rw [h1]
    _ = (rescale (-1 : ℚ) F)⁻¹ := mul_one _

private lemma rescale_neg_one_invert (F : ℚ⟦X⟧) :
    rescale (-1 : ℚ) (invert F) = inverti (rescale (-1 : ℚ) F) := by
  unfold invert inverti
  rw [map_mul, rescale_neg_one_inv (1 - X * F) (by simp)]
  congr 2
  rw [map_sub, map_one, map_mul, rescale_X]
  simp [sub_eq_add_neg]

private lemma rescale_neg_one_invert_iterate (n : ℕ) (F : ℚ⟦X⟧) :
    rescale (-1 : ℚ) (invert^[n] F) = inverti^[n] (rescale (-1 : ℚ) F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rescale_neg_one_invert, ih]

private lemma rescale_neg_one_mk_of_odd_zero (a : ℕ → ℚ) (hodd : ∀ k : ℕ, a (2 * k + 1) = 0) :
    rescale (-1 : ℚ) (mk a) = mk a := by
  ext k
  rw [coeff_rescale, coeff_mk]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpow : (-1 : ℚ) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hpow, one_mul]
  · rw [hodd m, mul_zero]

end OMA.S_oeis_a073133

open PowerSeries OMA.S_oeis_a073133 in
theorem OMA.solution : type_of% @OMA.S_oeis_a073133.main := by
  intro a _ hodd _ n
  constructor
  · intro k
    have h : inverti^[n] (mk a) = rescale (-1 : ℚ) (invert^[n] (mk a)) := by
      rw [rescale_neg_one_invert_iterate, rescale_neg_one_mk_of_odd_zero a hodd]
    rw [h, coeff_rescale]
  · rw [two_mul, Function.iterate_add_apply, invert_iterate_inverti_iterate]
