import OMAStatements.S_mo_376233
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Crux: ∀ (M : Mat2) (F : BinaryQuartic),
--   invJ (actMat2 M F) = M.det ^ 6 * invJ F.

open OMA.S_mo_376233

set_option maxHeartbeats 2000000 in
private theorem invJ_covariance (M : Mat2) (F : BinaryQuartic) :
    invJ (actMat2 M F) = M.det ^ 6 * invJ F := by
  simp only [invJ, actMat2, Mat2.det]
  ring

private theorem invI_covariance (M : Mat2) (F : BinaryQuartic) :
    invI (actMat2 M F) = M.det ^ 4 * invI F := by
  simp only [invI, actMat2, Mat2.det]
  ring

private theorem quartic_coords {x y : QuarticElem}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2)
    (h3 : x.c3 = y.c3) : x = y := by
  cases x
  cases y
  simp_all

private theorem cubic_coords {x y : CubicElem}
    (h0 : x.d0 = y.d0) (h1 : x.d1 = y.d1) (h2 : x.d2 = y.d2) : x = y := by
  cases x
  cases y
  simp_all

set_option maxHeartbeats 2000000 in
private theorem quartic_algebra (F : BinaryQuartic) (x y z : QuarticElem) :
    quarticMul F x y = quarticMul F y x ∧
    quarticMul F (quarticMul F x y) z = quarticMul F x (quarticMul F y z) ∧
    quarticMul F QuarticElem.one x = x ∧
    quarticMul F x (y.add z) = (quarticMul F x y).add (quarticMul F x z) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply quartic_coords <;>
    simp only [quarticMul, QuarticElem.one, QuarticElem.add] <;>
    ring

set_option maxHeartbeats 2000000 in
private theorem cubic_algebra (F : BinaryQuartic) (x y z : CubicElem) :
    cubicMul F x y = cubicMul F y x ∧
    cubicMul F (cubicMul F x y) z = cubicMul F x (cubicMul F y z) ∧
    cubicMul F CubicElem.one x = x ∧
    cubicMul F x (y.add z) = (cubicMul F x y).add (cubicMul F x z) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply cubic_coords <;>
    simp only [cubicMul, CubicElem.one, CubicElem.add] <;>
    ring

set_option maxHeartbeats 2000000 in
private theorem quartic_discriminant_relation (F : BinaryQuartic) :
    27 * quarticDisc F = 4 * invI F ^ 3 - invJ F ^ 2 := by
  simp [quarticDisc, det4, quarticTrace, quarticMul, invI, invJ]
  ring

set_option maxHeartbeats 2000000 in
private theorem cubic_discriminant_relation (F : BinaryQuartic) :
    27 * cubicDisc F = 4 * invI F ^ 3 - invJ F ^ 2 := by
  simp [cubicDisc, cubicTrace, cubicMul, invI, invJ]
  ring

private theorem centered_cube (F : BinaryQuartic) :
    cubicMul F (cubicMul F (centeredGen F) (centeredGen F)) (centeredGen F) =
      ⟨-3 * invI F * F.a2 - invJ F, 9 * invI F, 0⟩ := by
  apply cubic_coords <;>
    simp only [cubicMul, centeredGen, invI, invJ] <;>
    ring

private theorem centered_traces (F : BinaryQuartic) :
    cubicTrace F (centeredGen F) = 0 ∧
    cubicTrace F (cubicMul F (centeredGen F) (centeredGen F)) = 6 * invI F ∧
    cubicTrace F (cubicMul F (cubicMul F (centeredGen F) (centeredGen F))
      (centeredGen F)) = -3 * invJ F := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [cubicTrace, centeredGen]
    ring
  · simp only [cubicTrace, cubicMul, centeredGen, invI]
    ring
  · rw [centered_cube]
    simp only [cubicTrace]
    ring

private theorem centered_shifted_product (F : BinaryQuartic) :
    cubicMul F (centeredGen F)
      ((cubicMul F (centeredGen F) (centeredGen F)).add
        (CubicElem.smul (-3 * invI F) CubicElem.one)) = ⟨-invJ F, 0, 0⟩ := by
  apply cubic_coords <;>
    simp only [cubicMul, centeredGen, CubicElem.add, CubicElem.smul, CubicElem.one,
      invI, invJ] <;>
    ring

theorem OMA.solution : type_of% @OMA.S_mo_376233.main := by
  refine ⟨?_, ?_, quartic_algebra, cubic_algebra, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M F
    exact ⟨invI_covariance M F, invJ_covariance M F⟩
  · intro M F h
    have ⟨hI, hJ⟩ : invI (actMat2 M F) = invI F ∧ invJ (actMat2 M F) = invJ F := by
      rw [invI_covariance, invJ_covariance]
      rcases h with h | h <;> norm_num [h]
    refine ⟨hI, hJ, ?_⟩
    have hdisc := quartic_discriminant_relation (actMat2 M F)
    rw [hI, hJ, ← quartic_discriminant_relation F] at hdisc
    omega
  · intro F
    refine ⟨quartic_discriminant_relation F, ?_⟩
    have h := (cubic_discriminant_relation F).trans (quartic_discriminant_relation F).symm
    omega
  · intro F
    dsimp only
    obtain ⟨h1, h2, h3⟩ := centered_traces F
    refine ⟨h1, h2, h3, ?_⟩
    rw [centered_cube]
    apply cubic_coords <;>
      simp only [centeredGen, CubicElem.add, CubicElem.smul, CubicElem.one] <;>
      ring
  · intro F
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [(centered_traces F).2.1]
      omega
    · rw [centered_cube]
      constructor
      · intro h
        simp [h, CubicElem.smul, CubicElem.one]
      · intro h
        have hd1 : 9 * invI F = 0 := by
          simpa [CubicElem.smul, CubicElem.one] using congrArg CubicElem.d1 h
        omega
    · intro h
      have hd : 27 * quarticDisc F = -(invJ F ^ 2) := by
        rw [quartic_discriminant_relation]
        simp [h]
      refine ⟨hd, ?_⟩
      rw [hd]
      exact neg_nonpos.mpr (sq_nonneg _)
  · intro F
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [(centered_traces F).2.2]
      omega
    · rw [centered_shifted_product]
      constructor
      · intro h
        simp [h]
      · intro h
        have hd0 : -invJ F = 0 := congrArg CubicElem.d0 h
        omega
    · intro h
      rw [quartic_discriminant_relation]
      simp [h]
  · intro F
    dsimp only
    rw [centered_cube]
    constructor
    · rintro ⟨hI, hJ⟩
      simp [hI, hJ]
    · intro h
      have hd1 : 9 * invI F = 0 := congrArg CubicElem.d1 h
      have hI : invI F = 0 := by omega
      have hd0 : -3 * invI F * F.a2 - invJ F = 0 := congrArg CubicElem.d0 h
      rw [hI, mul_zero, zero_mul, zero_sub] at hd0
      exact ⟨hI, by omega⟩
  · norm_num [invI, invJ, quarticDisc, det4, quarticTrace, quarticMul,
      cubicMul, centeredGen, CubicElem.add, CubicElem.smul, CubicElem.one]
