import OMAStatements.S_mo_466954
import Mathlib

/-!
Disproof of the statement of MathOverflow 466954 (is the splitting field of x^(2m) - p^(2(m-1))
over Q_p totally ramified for every prime p and every m >= 2): it fails for m = 2 and p = 3.

The splitting field L of x^4 - 9 = (x^2 - 3)(x^2 + 3) over Q_3 contains a with a^2 = 3 and b with
b^2 = -3, hence i = b / a with i^2 = -1. This i is integral over Z_3. If P is a maximal ideal of
the ring of integers O of L and some x in Z_3 lies in the residue class of i modulo P, then
x^2 + 1 lies in P. But x^2 + 1 is a unit of Z_3 for every x in Z_3, because t^2 + 1 is not zero
for the three elements t of Z/3. So P would contain a unit, which is impossible. Hence at every
maximal ideal of O the residue field is larger than F_3.
-/

namespace OMA.P_mo_466954

open Polynomial

instance fact3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- For every 3-adic integer `x`, `x^2 + 1` is a unit. -/
lemma isUnit_sq_add_one (x : ℤ_[3]) : IsUnit (x ^ 2 + 1) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  rw [map_add, map_pow, map_one]
  generalize PadicInt.toZMod x = t
  revert t
  decide

/-- A field containing square roots of `3` and `-3` in which `3 ≠ 0` contains a square root of
`-1`. -/
lemma exists_sq_eq_neg_one {L : Type*} [Field L] [Algebra ℚ_[3] L]
    (h : ((X ^ 4 - C ((3 : ℚ_[3]) ^ 2) : ℚ_[3][X]).map (algebraMap ℚ_[3] L)).Splits) :
    ∃ i : L, i ^ 2 = -1 := by
  have h3 : (algebraMap ℚ_[3] L 3) ≠ 0 := by
    rw [Ne, map_eq_zero]; norm_num
  have hf : ((X ^ 4 - C ((3 : ℚ_[3]) ^ 2) : ℚ_[3][X]).map (algebraMap ℚ_[3] L)) =
      (X ^ 2 - C (algebraMap ℚ_[3] L 3)) * (X ^ 2 + C (algebraMap ℚ_[3] L 3)) := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_pow]
    ring
  have hne : ((X ^ 4 - C ((3 : ℚ_[3]) ^ 2) : ℚ_[3][X]).map (algebraMap ℚ_[3] L)) ≠ 0 := by
    rw [hf]
    apply mul_ne_zero
    · exact X_pow_sub_C_ne_zero (by norm_num) _
    · exact X_pow_add_C_ne_zero (by norm_num) _
  have h1 : (X ^ 2 - C (algebraMap ℚ_[3] L 3) : L[X]).Splits :=
    h.of_dvd hne (hf ▸ Dvd.intro _ rfl)
  have h2 : (X ^ 2 + C (algebraMap ℚ_[3] L 3) : L[X]).Splits :=
    h.of_dvd hne (hf ▸ Dvd.intro_left _ rfl)
  obtain ⟨a, ha⟩ := h1.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (by norm_num)]; norm_num)
  obtain ⟨b, hb⟩ := h2.exists_eval_eq_zero (by rw [degree_X_pow_add_C (by norm_num)]; norm_num)
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_C] at ha hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply h3
    linear_combination -ha
  refine ⟨b / a, ?_⟩
  field_simp
  linear_combination hb + ha

/-- A field extension of the 3-adic numbers that contains a square root of `-1` is not totally
ramified: the residue field at every maximal ideal of its ring of integers contains a square root
of `-1`, and the field with 3 elements does not. -/
lemma not_isTotallyRamified {L : Type*} [Field L] [Algebra ℚ_[3] L] (h : ∃ i : L, i ^ 2 = -1) :
    ¬ OMA.S_mo_466954.IsTotallyRamified 3 L := by
  intro key
  unfold OMA.S_mo_466954.IsTotallyRamified at key
  let _ : Algebra ℤ_[3] L := ((algebraMap ℚ_[3] L).comp (algebraMap ℤ_[3] ℚ_[3])).toAlgebra
  obtain ⟨P, hP, hsurj⟩ := key
  obtain ⟨i, hi⟩ := h
  have hint : IsIntegral ℤ_[3] i := by
    refine ⟨X ^ 2 + 1, ?_, ?_⟩
    · simpa using monic_X_pow_add_C (1 : ℤ_[3]) (n := 2) (by norm_num)
    · simp [hi]
  let ι : integralClosure ℤ_[3] L := ⟨i, hint⟩
  have hι : ι ^ 2 + 1 = 0 := by
    apply Subtype.ext
    simp [ι, hi]
  obtain ⟨x, hx⟩ := hsurj (Ideal.Quotient.mk P ι)
  simp only at hx
  have hmem : algebraMap ℤ_[3] (integralClosure ℤ_[3] L) (x ^ 2 + 1) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_pow, map_one, map_add, map_pow, map_one, hx,
      ← map_pow, ← map_one (Ideal.Quotient.mk P), ← map_add, hι, map_zero]
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem ((isUnit_sq_add_one x).map _))

/-- The splitting field of `x^4 - 3^2` over the 3-adic numbers contains a square root of `-1`. -/
lemma splittingField_exists_sq :
    ∃ i : (X ^ (2 * 2) - C (((3 : ℕ) : ℚ_[3]) ^ (2 * (2 - 1))) : ℚ_[3][X]).SplittingField,
      i ^ 2 = -1 := by
  have hsplit :=
    SplittingField.splits (X ^ (2 * 2) - C (((3 : ℕ) : ℚ_[3]) ^ (2 * (2 - 1))) : ℚ_[3][X])
  exact exists_sq_eq_neg_one (by simpa using hsplit)

end OMA.P_mo_466954

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466954.main) := by
  intro hmain
  exact OMA.P_mo_466954.not_isTotallyRamified OMA.P_mo_466954.splittingField_exists_sq
    (@hmain 3 OMA.P_mo_466954.fact3 2 le_rfl)
