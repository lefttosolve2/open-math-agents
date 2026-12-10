import OMAStatements.S_mo_287434
import Mathlib

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unnecessarySimpa false

namespace OMA.Aux287434
open OMA.S_mo_287434

lemma re_zero {R : Type} [Field R] {a x : R} (h2 : (2 : R) ≠ 0) (ha : a ≠ 0) (h : a * x = -a * x) :
    x = 0 := by
  have : (2 * a) * x = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' (mul_ne_zero h2 ha)
  · exact h'

lemma emb_ne {F R : Type} [Field F] [Field R] (ι : FieldEmbed F R) {a : F} (ha : a ≠ 0) :
    ι.toFun a ≠ 0 := by
  intro h
  have := ι.map_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, ι.map_one, h, zero_mul] at this
  exact one_ne_zero this

lemma sq_one {R : Type} [Field R] {s : R} (h : s * s = 1) : s = 1 ∨ s = -1 := by
  have : (s - 1) * (s + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · left; linear_combination h'
  · right; linear_combination h'

lemma part1 (R : Type) [Field R] (a b : R) (J : Mat2C R) (h2 : (2 : R) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hJ : IsPolarizedComplexStructure a b J) :
    J = Mat2C.posI ∨ J = Mat2C.negI ∨ Cpx.add J.a11 J.a22 = Cpx.zero := by
  obtain ⟨⟨x1, s⟩, ⟨pr, pi⟩, ⟨qr, qi⟩, ⟨x2, t⟩⟩ := J
  obtain ⟨hsq, h11, h22, h12r, h12i⟩ := hJ
  simp only [Mat2C.mul, Mat2C.negId, Cpx.add, Cpx.mul, Cpx.neg, Cpx.one, Cpx.zero, Mat2C.mk.injEq,
    Cpx.mk.injEq] at hsq h11 h22 h12r h12i
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, ⟨e5, e6⟩, ⟨e7, e8⟩⟩ := hsq
  have hx1 := re_zero h2 ha h11
  have hx2 := re_zero h2 hb h22
  subst hx1 hx2
  simp only [Mat2C.posI, Mat2C.negI, Cpx.I, Cpx.neg, Cpx.zero, Cpx.add, Mat2C.mk.injEq, Cpx.mk.injEq]
  by_cases hst : s + t = 0
  · right; right; exact ⟨by ring, hst⟩
  · have hpi : pi = 0 := by
      have : (s + t) * pi = 0 := by linear_combination (-1) * e3
      exact (mul_eq_zero.mp this).resolve_left hst
    have hpr : pr = 0 := by
      have : (s + t) * pr = 0 := by linear_combination e4
      exact (mul_eq_zero.mp this).resolve_left hst
    have hqi : qi = 0 := by
      have : (s + t) * qi = 0 := by linear_combination (-1) * e5
      exact (mul_eq_zero.mp this).resolve_left hst
    have hqr : qr = 0 := by
      have : (s + t) * qr = 0 := by linear_combination e6
      exact (mul_eq_zero.mp this).resolve_left hst
    subst hpi hpr hqi hqr
    have hs : s * s = 1 := by linear_combination (-1) * e1
    have ht : t * t = 1 := by linear_combination (-1) * e7
    rcases sq_one hs with rfl | rfl <;> rcases sq_one ht with rfl | rfl
    · left; simp
    · exact absurd (by ring) hst
    · exact absurd (by ring) hst
    · right; left; simp

set_option maxHeartbeats 1000000 in
lemma P2 : ∀ (F R : Type) [Field F] [Field R] (ι : FieldEmbed F R) (a b : F) (J : Mat2C R),
      (2 : F) ≠ 0 → (2 : R) ≠ 0 → a ≠ 0 → b ≠ 0 →
      IsPolarizedComplexStructure (ι.toFun a) (ι.toFun b) J →
      Cpx.add J.a11 J.a22 = Cpx.zero →
      InRatEnd ι J idMat4 ∧
      InRatEnd ι J iKMat4 ∧
      InRatEnd ι J (tQuatMat4 a b) ∧
      InRatEnd ι J (mulMat4 iKMat4 (tQuatMat4 a b)) ∧
      (∀ i j : Fin 4, mulMat4 (tQuatMat4 a b) iKMat4 i j = -mulMat4 iKMat4 (tQuatMat4 a b) i j) ∧
      (∀ i j : Fin 4, mulMat4 (tQuatMat4 a b) (tQuatMat4 a b) i j = -(a * b) * idMat4 i j) ∧
      IsLinIndep4 idMat4 iKMat4 (tQuatMat4 a b) (mulMat4 iKMat4 (tQuatMat4 a b)) := by
  intro F R _ _ ι a b J h2F h2R ha hb hJ htr
  have hιa := emb_ne ι ha
  have hιb := emb_ne ι hb
  obtain ⟨⟨x1, s⟩, ⟨pr, pi⟩, ⟨qr, qi⟩, ⟨x2, t⟩⟩ := J
  obtain ⟨_, h11, h22, h12r, h12i⟩ := hJ
  simp only at h11 h22 h12r h12i
  have hx1 := re_zero h2R hιa h11
  have hx2 := re_zero h2R hιb h22
  subst hx1 hx2
  simp only [Cpx.add, Cpx.zero, Cpx.mk.injEq] at htr
  have ht : t = -s := by linear_combination htr.2
  subst ht
  have m0 := ι.map_zero
  have m1 := ι.map_one
  have mn := ι.map_neg
  have ma := ι.map_add
  have mm := ι.map_mul
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [InRatEnd, mulMat4, mapMat4, fromMat2C, idMat4, m0, m1]
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [InRatEnd, mulMat4, mapMat4, fromMat2C, iKMat4, Mat2C.posI, Cpx.I, Cpx.zero, m0, m1, mn] <;>
      ring1
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [InRatEnd, mulMat4, mapMat4, fromMat2C, tQuatMat4, m0, m1, mn] <;>
      first
      | ring1
      | linear_combination h12r
      | linear_combination -h12r
      | linear_combination h12i
      | linear_combination -h12i
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [InRatEnd, mulMat4, mapMat4, fromMat2C, tQuatMat4, iKMat4, Mat2C.posI, Cpx.I, Cpx.zero,
        m0, m1, mn, ma, mm] <;>
      first
      | ring1
      | linear_combination h12r
      | linear_combination -h12r
      | linear_combination h12i
      | linear_combination -h12i
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [mulMat4, tQuatMat4, iKMat4, fromMat2C, Mat2C.posI, Cpx.I, Cpx.zero]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [mulMat4, tQuatMat4, idMat4] <;> ring1
  · intro c0 c1 c2 c3 h
    have e00 := congrFun (congrFun h 0) 0
    have e10 := congrFun (congrFun h 1) 0
    have e02 := congrFun (congrFun h 0) 2
    have e03 := congrFun (congrFun h 0) 3
    simp [linComb4, idMat4, iKMat4, fromMat2C, Mat2C.posI, Cpx.I, Cpx.zero, tQuatMat4, mulMat4] at e00 e10 e02 e03
    refine ⟨e00, e10, ?_, ?_⟩
    · rcases e02 with h | h <;> first | exact h | exact absurd h hb
    · rcases e03 with h | h <;> first | exact h | exact absurd h hb

set_option maxHeartbeats 1000000 in
lemma pn_case {F R : Type} [Field F] [Field R] (ι : FieldEmbed F R) (J : Mat2C R)
    (hJ : J = Mat2C.posI ∨ J = Mat2C.negI) :
    (∃ M0 M1 M2 M3 : Mat4 F,
        InRatEnd ι J M0 ∧ InRatEnd ι J M1 ∧ InRatEnd ι J M2 ∧ InRatEnd ι J M3 ∧
        IsLinIndep4 M0 M1 M2 M3) ∧
      (∃ M N : Mat4 F,
        InRatEnd ι J M ∧ InRatEnd ι J N ∧ mulMat4 M N ≠ mulMat4 N M) := by
  have m0 := ι.map_zero
  have m1 := ι.map_one
  have mn := ι.map_neg
  rcases hJ with rfl | rfl
  · refine ⟨⟨idMat4, iKMat4, fromMat2C ⟨Cpx.zero, Cpx.one, Cpx.zero, Cpx.zero⟩,
          fromMat2C ⟨Cpx.zero, Cpx.zero, Cpx.one, Cpx.zero⟩, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨fromMat2C ⟨Cpx.zero, Cpx.one, Cpx.zero, Cpx.zero⟩,
          fromMat2C ⟨Cpx.zero, Cpx.zero, Cpx.one, Cpx.zero⟩, ?_, ?_, ?_⟩⟩
    all_goals first
      | (intro c0 c1 c2 c3 h
         have e00 := congrFun (congrFun h 0) 0
         have e10 := congrFun (congrFun h 1) 0
         have e02 := congrFun (congrFun h 0) 2
         have e20 := congrFun (congrFun h 2) 0
         simp [linComb4, idMat4, iKMat4, fromMat2C, Mat2C.posI, Cpx.I, Cpx.zero, Cpx.one] at e00 e10 e02 e20
         exact ⟨e00, e10, e02, e20⟩)
      | (intro h
         have e := congrFun (congrFun h 0) 0
         simp [mulMat4, fromMat2C, Cpx.zero, Cpx.one] at e)
      | (funext i j
         fin_cases i <;> fin_cases j <;>
           simp [InRatEnd, mulMat4, mapMat4, fromMat2C, idMat4, iKMat4, Mat2C.posI, Mat2C.negI,
             Cpx.I, Cpx.zero, Cpx.one, Cpx.neg, m0, m1, mn] <;> ring1)
  · refine ⟨⟨idMat4, iKMat4, fromMat2C ⟨Cpx.zero, Cpx.one, Cpx.zero, Cpx.zero⟩,
          fromMat2C ⟨Cpx.zero, Cpx.zero, Cpx.one, Cpx.zero⟩, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨fromMat2C ⟨Cpx.zero, Cpx.one, Cpx.zero, Cpx.zero⟩,
          fromMat2C ⟨Cpx.zero, Cpx.zero, Cpx.one, Cpx.zero⟩, ?_, ?_, ?_⟩⟩
    all_goals first
      | (intro c0 c1 c2 c3 h
         have e00 := congrFun (congrFun h 0) 0
         have e10 := congrFun (congrFun h 1) 0
         have e02 := congrFun (congrFun h 0) 2
         have e20 := congrFun (congrFun h 2) 0
         simp [linComb4, idMat4, iKMat4, fromMat2C, Mat2C.posI, Cpx.I, Cpx.zero, Cpx.one] at e00 e10 e02 e20
         exact ⟨e00, e10, e02, e20⟩)
      | (intro h
         have e := congrFun (congrFun h 0) 0
         simp [mulMat4, fromMat2C, Cpx.zero, Cpx.one] at e)
      | (funext i j
         fin_cases i <;> fin_cases j <;>
           simp [InRatEnd, mulMat4, mapMat4, fromMat2C, idMat4, iKMat4, Mat2C.posI, Mat2C.negI,
             Cpx.I, Cpx.zero, Cpx.one, Cpx.neg, m0, m1, mn] <;> ring1)

end OMA.Aux287434

open OMA.S_mo_287434 OMA.Aux287434 in
/-- Coordinate computation: polarization forces Re(J₁₁)=Re(J₂₂)=0, and then either J=±i or tr J=0; the quaternion-type endomorphisms are checked entrywise. -/
theorem OMA.solution : type_of% @OMA.S_mo_287434.main := by
  -- part 2 as a reusable statement
  refine ⟨part1, P2, ?_, ?_⟩
  · intro F R _ _ ι a b J h2F h2R ha hb hJ
    have hιa := emb_ne ι ha
    have hιb := emb_ne ι hb
    have m0 := ι.map_zero
    have m1 := ι.map_one
    have mn := ι.map_neg
    rcases part1 R _ _ J h2R hιa hιb hJ with rfl | rfl | htr
    · exact pn_case ι _ (Or.inl rfl)
    · exact pn_case ι _ (Or.inr rfl)
    · obtain ⟨_, hK, hT, _, hanti, _, hind⟩ := P2 F R ι a b J h2F h2R ha hb hJ htr
      refine ⟨⟨_, _, _, _, P2 F R ι a b J h2F h2R ha hb hJ htr |>.1, hK, hT,
        (P2 F R ι a b J h2F h2R ha hb hJ htr).2.2.2.1, hind⟩, ⟨iKMat4, tQuatMat4 a b, hK, hT, ?_⟩⟩
      intro h
      have e := congrFun (congrFun h 0) 3
      have e2 := hanti 0 3
      rw [← e] at e2
      have : (2 : F) * mulMat4 iKMat4 (tQuatMat4 a b) 0 3 = 0 := by linear_combination e2
      simp [mulMat4, iKMat4, tQuatMat4, fromMat2C, Mat2C.posI, Cpx.I, Cpx.zero] at this
      rcases this with h' | h'
      · exact h2F h'
      · exact hb h'

  · intro F _ M
    have key : ∀ M : Mat2 F, mulMat2 M iKMat2 = mulMat2 iKMat2 M ↔ ∃ z : Cpx F, M = fromCpx z := by
      intro M
      constructor
      · intro h
        have e00 := congrFun (congrFun h 0) 0
        have e01 := congrFun (congrFun h 0) 1
        simp [mulMat2, iKMat2] at e00 e01
        refine ⟨⟨M 0 0, M 1 0⟩, ?_⟩
        funext i j
        fin_cases i <;> fin_cases j <;> simp [fromCpx] <;>
          first | rfl | linear_combination e00 | linear_combination -e00 | linear_combination e01 | linear_combination -e01
      · rintro ⟨z, rfl⟩
        funext i j
        fin_cases i <;> fin_cases j <;> simp [mulMat2, iKMat2, fromCpx]
    refine ⟨key M, fun N hM hN => ?_⟩
    obtain ⟨z, rfl⟩ := (key M).mp hM
    obtain ⟨w, rfl⟩ := (key N).mp hN
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mulMat2, fromCpx] <;> ring1
