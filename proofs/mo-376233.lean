import OMAStatements.S_mo_376233
import Mathlib

-- Problem: mo-376233
-- Upstream: https://mathoverflow.net/questions/376233
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_376233 in
theorem OMA.h_I (M : Mat2) (F : BinaryQuartic) : invI (actMat2 M F) = M.det ^ 4 * invI F := by
  cases M; cases F; simp only [invI, actMat2, Mat2.det]; grind

open OMA.S_mo_376233 in
theorem OMA.h_J (M : Mat2) (F : BinaryQuartic) : invJ (actMat2 M F) = M.det ^ 6 * invJ F := by
  cases M; cases F; simp only [invJ, actMat2, Mat2.det]; grind

open OMA.S_mo_376233 in
theorem OMA.h_qd (F : BinaryQuartic) : 27 * quarticDisc F = 4 * invI F ^ 3 - invJ F ^ 2 := by
  cases F; simp only [quarticDisc, det4, quarticTrace, quarticMul, invI, invJ]; grind

open OMA.S_mo_376233 in
theorem OMA.h_cd (F : BinaryQuartic) : 27 * cubicDisc F = 4 * invI F ^ 3 - invJ F ^ 2 := by
  cases F; simp only [cubicDisc, cubicTrace, cubicMul, invI, invJ]; grind

open OMA.S_mo_376233 in
theorem OMA.h_qassoc (F : BinaryQuartic) (x y z : QuarticElem) :
    quarticMul F (quarticMul F x y) z = quarticMul F x (quarticMul F y z) := by
  cases F; cases x; cases y; cases z; simp only [quarticMul, QuarticElem.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

open OMA.S_mo_376233 in
theorem OMA.h_cassoc (F : BinaryQuartic) (x y z : CubicElem) :
    cubicMul F (cubicMul F x y) z = cubicMul F x (cubicMul F y z) := by
  cases F; cases x; cases y; cases z; simp only [cubicMul, CubicElem.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

open OMA.S_mo_376233 in
theorem OMA.h_t3 (F : BinaryQuartic) :
    cubicMul F (cubicMul F (centeredGen F) (centeredGen F)) (centeredGen F) =
      ⟨-invJ F - 3 * invI F * F.a2, 9 * invI F, 0⟩ := by
  cases F; simp only [centeredGen, cubicMul, invI, invJ, CubicElem.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

open OMA.S_mo_376233 in
theorem OMA.h_tr2 (F : BinaryQuartic) :
    cubicTrace F (cubicMul F (centeredGen F) (centeredGen F)) = 6 * invI F := by
  cases F; simp only [centeredGen, cubicMul, cubicTrace, invI]; grind

open OMA.S_mo_376233 in
theorem OMA.h_tr3 (F : BinaryQuartic) :
    cubicTrace F (cubicMul F (cubicMul F (centeredGen F) (centeredGen F)) (centeredGen F)) =
      -3 * invJ F := by
  cases F; simp only [centeredGen, cubicMul, cubicTrace, invJ]; grind

open OMA.S_mo_376233 in
theorem OMA.h_t4 (F : BinaryQuartic) :
    cubicMul F (centeredGen F) ((cubicMul F (centeredGen F) (centeredGen F)).add
      (CubicElem.smul (-3 * invI F) CubicElem.one)) = ⟨-invJ F, 0, 0⟩ := by
  cases F; simp only [centeredGen, cubicMul, CubicElem.add, CubicElem.smul, CubicElem.one,
    invI, invJ, CubicElem.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

open OMA.S_mo_376233 in
theorem OMA.solution : type_of% @OMA.S_mo_376233.main := by
  refine ⟨fun M F => ⟨OMA.h_I M F, OMA.h_J M F⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M F h
    have h1 := OMA.h_I M F
    have h2 := OMA.h_J M F
    have h3 := OMA.h_qd F
    have h4 := OMA.h_qd (actMat2 M F)
    rcases h with h | h <;> rw [h] at h1 h2 <;> grind
  · intro F x y z
    refine ⟨?_, OMA.h_qassoc F x y z, ?_, ?_⟩ <;>
    · cases F; cases x; cases y; cases z
      simp only [quarticMul, QuarticElem.one, QuarticElem.add, QuarticElem.mk.injEq]
      grind
  · intro F x y z
    refine ⟨?_, OMA.h_cassoc F x y z, ?_, ?_⟩ <;>
    · cases F; cases x; cases y; cases z
      simp only [cubicMul, CubicElem.one, CubicElem.add, CubicElem.mk.injEq]
      grind
  · intro F
    have h1 := OMA.h_qd F
    have h2 := OMA.h_cd F
    exact ⟨h1, by grind⟩
  · intro F
    dsimp only
    refine ⟨?_, OMA.h_tr2 F, OMA.h_tr3 F, ?_⟩
    · cases F; simp only [centeredGen, cubicTrace]; grind
    · rw [OMA.h_t3]
      simp only [centeredGen, CubicElem.add, CubicElem.smul, CubicElem.one, CubicElem.mk.injEq]
      grind
  · intro F
    dsimp only
    rw [OMA.h_tr2, OMA.h_t3]
    have h1 := OMA.h_qd F
    have h2 : 0 ≤ invJ F * invJ F := by
      rcases Int.le_total 0 (invJ F) with h | h
      · exact Int.mul_nonneg h h
      · have h' := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
        rwa [Int.neg_mul_neg] at h'
    simp only [CubicElem.smul, CubicElem.one, CubicElem.mk.injEq]
    refine ⟨by grind, by grind, fun h => ⟨by grind, by grind⟩⟩
  · intro F
    dsimp only
    rw [OMA.h_tr3, OMA.h_t4]
    have h1 := OMA.h_qd F
    simp only [CubicElem.mk.injEq]
    refine ⟨by grind, by grind, fun h => by grind⟩
  · intro F
    dsimp only
    rw [OMA.h_t3]
    simp only [CubicElem.mk.injEq]
    grind
  · constructor
    · dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl
    · dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl
