import OMAStatements.S_mo_376233
import Mathlib
namespace OMA.S_mo_376233

set_option maxHeartbeats 4000000 in
theorem actI (M : Mat2) (F : BinaryQuartic) : invI (actMat2 M F) = M.det ^ 4 * invI F := by
  obtain ⟨m1, m2, m3, m4⟩ := M; obtain ⟨a4, a3, a2, a1, a0⟩ := F
  simp only [invI, actMat2, Mat2.det]; ring

set_option maxHeartbeats 16000000 in
theorem actJ (M : Mat2) (F : BinaryQuartic) : invJ (actMat2 M F) = M.det ^ 6 * invJ F := by
  obtain ⟨m1, m2, m3, m4⟩ := M; obtain ⟨a4, a3, a2, a1, a0⟩ := F
  simp only [invJ, actMat2, Mat2.det]; ring

set_option maxHeartbeats 4000000 in
theorem discF (F : BinaryQuartic) : 27 * quarticDisc F = 4 * invI F ^ 3 - invJ F ^ 2 := by
  obtain ⟨a4, a3, a2, a1, a0⟩ := F
  simp only [quarticDisc, det4, quarticTrace, quarticMul, invI, invJ]
  ring

set_option maxHeartbeats 4000000 in
theorem cdiscF (F : BinaryQuartic) : cubicDisc F = quarticDisc F := by
  obtain ⟨a4, a3, a2, a1, a0⟩ := F
  simp only [cubicDisc, quarticDisc, det4, quarticTrace, quarticMul, cubicTrace, cubicMul]
  ring

theorem qcomm (F : BinaryQuartic) (x y : QuarticElem) : quarticMul F x y = quarticMul F y x := by
  simp only [quarticMul, QuarticElem.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

set_option maxHeartbeats 4000000 in
theorem qassoc (F : BinaryQuartic) (x y z : QuarticElem) :
    quarticMul F (quarticMul F x y) z = quarticMul F x (quarticMul F y z) := by
  simp only [quarticMul, QuarticElem.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem qone (F : BinaryQuartic) (x : QuarticElem) : quarticMul F QuarticElem.one x = x := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  simp only [quarticMul, QuarticElem.one, QuarticElem.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem qdist (F : BinaryQuartic) (x y z : QuarticElem) :
    quarticMul F x (y.add z) = (quarticMul F x y).add (quarticMul F x z) := by
  simp only [quarticMul, QuarticElem.add, QuarticElem.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem ccomm (F : BinaryQuartic) (x y : CubicElem) : cubicMul F x y = cubicMul F y x := by
  simp only [cubicMul, CubicElem.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

set_option maxHeartbeats 4000000 in
theorem cassoc (F : BinaryQuartic) (x y z : CubicElem) :
    cubicMul F (cubicMul F x y) z = cubicMul F x (cubicMul F y z) := by
  simp only [cubicMul, CubicElem.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem cone (F : BinaryQuartic) (x : CubicElem) : cubicMul F CubicElem.one x = x := by
  obtain ⟨x0, x1, x2⟩ := x
  simp only [cubicMul, CubicElem.one, CubicElem.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem cdist (F : BinaryQuartic) (x y z : CubicElem) :
    cubicMul F x (y.add z) = (cubicMul F x y).add (cubicMul F x z) := by
  simp only [cubicMul, CubicElem.add, CubicElem.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem trt (F : BinaryQuartic) : cubicTrace F (centeredGen F) = 0 := by
  simp only [cubicTrace, centeredGen]; ring

theorem trt2 (F : BinaryQuartic) :
    cubicTrace F (cubicMul F (centeredGen F) (centeredGen F)) = 6 * invI F := by
  simp only [cubicTrace, cubicMul, centeredGen, invI]; ring

theorem t3eq (F : BinaryQuartic) :
    cubicMul F (cubicMul F (centeredGen F) (centeredGen F)) (centeredGen F) =
      ⟨-3 * invI F * F.a2 - invJ F, 9 * invI F, 0⟩ := by
  simp only [cubicMul, centeredGen, invI, invJ, CubicElem.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem trt3 (F : BinaryQuartic) :
    cubicTrace F (cubicMul F (cubicMul F (centeredGen F) (centeredGen F)) (centeredGen F)) =
      -3 * invJ F := by
  rw [t3eq]; simp only [cubicTrace, invI]; ring

theorem tt2 (F : BinaryQuartic) :
    cubicMul F (centeredGen F) ((cubicMul F (centeredGen F) (centeredGen F)).add
      (CubicElem.smul (-3 * invI F) CubicElem.one)) = ⟨-invJ F, 0, 0⟩ := by
  simp only [cubicMul, centeredGen, invI, invJ, CubicElem.add, CubicElem.smul, CubicElem.one,
    CubicElem.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

end OMA.S_mo_376233

open OMA.S_mo_376233 in
/-- Binary quartic invariants I, J are SL2-semi-invariants of weights 4 and 6; the quartic and cubic resolvent rings are commutative associative unital, 27·disc = 4I³ − J², and the centered generator satisfies t³ = 3I·t − J. -/
theorem OMA.solution : type_of% @OMA.S_mo_376233.main := by
  refine ⟨fun M F => ⟨actI M F, actJ M F⟩, fun M F hM => ?_,
    fun F x y z => ⟨qcomm F x y, qassoc F x y z, qone F x, qdist F x y z⟩,
    fun F x y z => ⟨ccomm F x y, cassoc F x y z, cone F x, cdist F x y z⟩,
    fun F => ⟨discF F, cdiscF F⟩, fun F => ?_, fun F => ?_, fun F => ?_, fun F => ?_, ?_⟩
  · have h4 : M.det ^ 4 = 1 := by rcases hM with h | h <;> rw [h] <;> norm_num
    have h6 : M.det ^ 6 = 1 := by rcases hM with h | h <;> rw [h] <;> norm_num
    have hI : invI (actMat2 M F) = invI F := by rw [actI, h4, one_mul]
    have hJ : invJ (actMat2 M F) = invJ F := by rw [actJ, h6, one_mul]
    refine ⟨hI, hJ, ?_⟩
    have := discF (actMat2 M F)
    rw [hI, hJ, ← discF F] at this
    omega
  · dsimp only
    refine ⟨trt F, trt2 F, trt3 F, ?_⟩
    rw [t3eq]
    simp only [centeredGen, CubicElem.add, CubicElem.smul, CubicElem.one, CubicElem.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · dsimp only
    rw [trt2, t3eq]
    refine ⟨by omega, ?_, fun h => ?_⟩
    · simp only [CubicElem.smul, CubicElem.one, CubicElem.mk.injEq]
      constructor
      · intro h; rw [h]; simp
      · rintro ⟨-, h, -⟩; omega
    · have := discF F
      rw [h] at this
      constructor
      · rw [this]; ring
      · nlinarith [sq_nonneg (invJ F)]
  · dsimp only
    rw [trt3, tt2]
    refine ⟨by omega, ?_, fun h => ?_⟩
    · simp only [CubicElem.mk.injEq, neg_eq_zero, and_true]
    · have := discF F; rw [h] at this; rw [this]; ring
  · dsimp only
    rw [t3eq]
    simp only [CubicElem.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2]; simp
    · rintro ⟨h1, h2, -⟩
      have hI : invI F = 0 := by omega
      rw [hI] at h1
      exact ⟨hI, by linarith⟩
  · refine ⟨⟨by decide, by decide, by decide, ?_⟩, ⟨by decide, by decide, by decide, ?_⟩⟩
    · rw [t3eq]; simp [invI, invJ, CubicElem.smul, CubicElem.one]
    · have h := tt2 (⟨1, 0, 0, 0, 1⟩ : BinaryQuartic)
      have e : (-3 * invI ⟨1, 0, 0, 0, 1⟩ : Int) = -36 := by decide
      have e2 : (-invJ ⟨1, 0, 0, 0, 1⟩ : Int) = 0 := by decide
      rw [e, e2] at h
      exact h
