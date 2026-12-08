import OMAStatements.S_mo_153544
import Mathlib.Tactic

open MvPolynomial Set
open OMA.S_mo_153544

private theorem exponent_y (n : ℕ) (j : Fin (n + 1)) : exponent n j 1 = j.val := by
  simp [exponent, show (1 : Fin 2) ≠ 0 by decide]

private theorem exponent_injective (n : ℕ) : Function.Injective (exponent n) := by
  intro i j h
  apply Fin.ext
  simpa only [exponent_y] using congrArg (fun m : Fin 2 →₀ ℕ => m 1) h

private theorem coeff_form (n : ℕ) (v : Fin (n + 1) → ℚ) (j : Fin (n + 1)) :
    coeff (exponent n j) (homogeneousForm n v) = v j := by
  change coeff _ (∑ i, monomial (exponent n i) (v i)) = _
  simp only [coeff_sum, coeff_monomial, (exponent_injective n).eq_iff]
  simp

private theorem support_in_range (n : ℕ) (v : Fin (n + 1) → ℚ) (m : Fin 2 →₀ ℕ)
    (hm : m ∈ (homogeneousForm n v).support) : ∃ j, exponent n j = m := by
  by_contra! h
  apply (mem_support_iff.mp hm)
  change coeff _ (∑ i, monomial (exponent n i) (v i)) = _
  simp [coeff_sum, coeff_monomial, h]

private theorem in_relation (d n : ℕ) (v : Fin (n + 1) → ℚ) :
    homogeneousForm n v ∈ relation d ↔ ∀ j : Fin (n + 1), j.val < d → v j = 0 := by
  have hcriterion :
      homogeneousForm n v ∈ relation d ↔ ∀ m ∈ (homogeneousForm n v).support, d ≤ m 1 := by
    unfold relation
    rw [X_pow_eq_monomial]
    simpa only [Set.image_singleton, Set.mem_singleton_iff, exists_eq_left, Finsupp.single_le_iff]
      using (mem_ideal_span_monomial_image (x := homogeneousForm n v)
        (s := {Finsupp.single (1 : Fin 2) d}))
  rw [hcriterion]
  constructor
  · intro h j hj
    by_contra hj'
    have hsupport : exponent n j ∈ (homogeneousForm n v).support :=
      mem_support_iff.mpr (by rwa [coeff_form])
    have hjd := h (exponent n j) hsupport
    rw [exponent_y] at hjd
    exact (not_le_of_gt hj) hjd
  · intro h m hm
    obtain ⟨j, rfl⟩ := support_in_range n v m hm
    rw [exponent_y]
    by_contra! hj
    exact (mem_support_iff.mp hm) ((coeff_form n v j).trans (h j hj))

private def restrictCoeffs (d n : ℕ) :
    (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin (min d (n + 1)) → ℚ) where
  toFun v j := v (Fin.castLE (min_le_right d (n + 1)) j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem restrict_surjective (d n : ℕ) : Function.Surjective (restrictCoeffs d n) := by
  intro v
  refine ⟨fun j => if h : j.val < min d (n + 1) then v ⟨j.val, h⟩ else 0, ?_⟩
  funext j
  change (if h : j.val < min d (n + 1) then v ⟨j.val, h⟩ else 0) = v j
  rw [dif_pos j.isLt]

private theorem same_kernel (d n : ℕ) :
    (quotientForm d n).ker = (restrictCoeffs d n).ker := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change Ideal.Quotient.mk (relation d) (homogeneousForm n v) = 0 ↔ restrictCoeffs d n v = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, in_relation]
  constructor
  · intro h
    funext j
    exact h (Fin.castLE (min_le_right d (n + 1)) j) (j.isLt.trans_le (min_le_left _ _))
  · intro h j hj
    have hi : j.val < min d (n + 1) := lt_min hj j.isLt
    exact congrFun h ⟨j.val, hi⟩

private theorem graded_dimension (d n : ℕ) : hilbert d n = min d (n + 1) := by
  let q := (quotientForm d n).quotKerEquivRange
  let k := Submodule.quotEquivOfEq _ _ (same_kernel d n)
  let r := (restrictCoeffs d n).quotKerEquivOfSurjective (restrict_surjective d n)
  unfold hilbert
  rw [(q.symm.trans (k.trans r)).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_mo_153544.main := by
  refine ⟨graded_dimension, fun B => ⟨B + 2, B + 3, by omega, by omega, by omega, ?_, ?_⟩⟩
  · intro n hn
    rw [graded_dimension, graded_dimension, min_eq_right (by omega : n + 1 ≤ B + 2),
      min_eq_right (by omega : n + 1 ≤ B + 3)]
  · intro n hn
    exact ⟨(graded_dimension _ _).trans (min_eq_left (by omega)),
      (graded_dimension _ _).trans (min_eq_left (by omega))⟩
