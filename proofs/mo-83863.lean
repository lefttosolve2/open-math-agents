import OMAStatements.S_mo_83863
import Mathlib.Tactic.Ring

open OMA.S_mo_83863

private lemma map_zero_of_add {R : Type*} [CommRing R] {φ : R → R}
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) : φ 0 = 0 := by
  have h : φ 0 + φ 0 = φ 0 + 0 := by
    rw [← hadd 0 0, add_zero, add_zero]
  exact add_left_cancel h

private lemma map_neg_of_add {R : Type*} [CommRing R] {φ : R → R}
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (a : R) : φ (-a) = -φ a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hadd, neg_add_cancel, map_zero_of_add hadd]

private lemma map_sub_of_add {R : Type*} [CommRing R] {φ : R → R}
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (a b : R) : φ (a - b) = φ a - φ b := by
  rw [sub_eq_add_neg, hadd, map_neg_of_add hadd, ← sub_eq_add_neg]

private lemma mat2Mul_assoc {R : Type*} [CommRing R] (A B C : R × R × R × R) :
    mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) := by
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  rcases C with ⟨c1, c2, c3, c4⟩
  simp only [mat2Mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma mat2Mul_one_left {R : Type*} [CommRing R] (A : R × R × R × R) :
    mat2Mul (1, 0, 0, 1) A = A := by
  rcases A with ⟨a1, a2, a3, a4⟩
  simp only [mat2Mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma mat2Mul_one_right {R : Type*} [CommRing R] (A : R × R × R × R) :
    mat2Mul A (1, 0, 0, 1) = A := by
  rcases A with ⟨a1, a2, a3, a4⟩
  simp only [mat2Mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma mat2Trace_mul_comm {R : Type*} [CommRing R] (A B : R × R × R × R) :
    mat2Trace (mat2Mul A B) = mat2Trace (mat2Mul B A) := by
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  simp only [mat2Trace, mat2Mul]
  ring

private lemma mat2Det_mul {R : Type*} [CommRing R] (A B : R × R × R × R) :
    mat2Det (mat2Mul A B) = mat2Det A * mat2Det B := by
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  simp only [mat2Det, mat2Mul]
  ring

private lemma mat2Mul_add_left {R : Type*} [CommRing R] (A B C : R × R × R × R) :
    mat2Mul A (B.1 + C.1, B.2.1 + C.2.1, B.2.2.1 + C.2.2.1, B.2.2.2 + C.2.2.2) =
      let AB := mat2Mul A B
      let AC := mat2Mul A C
      (AB.1 + AC.1, AB.2.1 + AC.2.1, AB.2.2.1 + AC.2.2.1, AB.2.2.2 + AC.2.2.2) := by
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  rcases C with ⟨c1, c2, c3, c4⟩
  simp only [mat2Mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma mat2Mul_add_right {R : Type*} [CommRing R] (A B C : R × R × R × R) :
    mat2Mul (A.1 + B.1, A.2.1 + B.2.1, A.2.2.1 + B.2.2.1, A.2.2.2 + B.2.2.2) C =
      let AC := mat2Mul A C
      let BC := mat2Mul B C
      (AC.1 + BC.1, AC.2.1 + BC.2.1, AC.2.2.1 + BC.2.2.1, AC.2.2.2 + BC.2.2.2) := by
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  rcases C with ⟨c1, c2, c3, c4⟩
  simp only [mat2Mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_83863.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ f g
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩
      simp only [quatMul, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [quatMul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
      · simp only [quatMul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
      · simp only [quatMul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
      · simp only [quatMul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
      · simp only [quatMul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
    · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
      simp only [quatConj, quatMul, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · rintro ⟨a0, a1, a2, a3⟩
      simp only [quatMul, quatTrace, quatNorm, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
      simp only [quatNorm, quatMul]
      ring
    · simp only [quatTrace, quatMul]
      ring
  · intro R _ u v g
    constructor
    · simp only [quatTrace, quatMul]; ring
    · simp only [quatTrace, quatMul]; ring
  · intro R _ f s
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [splitHom, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
      simp only [splitHom, quatMul, mat2Mul, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · rintro ⟨a0, a1, a2, a3⟩
      simp only [mat2Trace, splitHom, quatTrace]
      ring
    · rintro ⟨a0, a1, a2, a3⟩
      simp only [mat2Det, splitHom, quatNorm]
      ring
  · intro R _ P P_inv φ hPP hP_invP hφ1 hφ_add hφ_mul
    have hφ0 : φ 0 = 0 := map_zero_of_add hφ_add
    have hφ_mat_mul : ∀ M N : R × R × R × R,
        (φ (mat2Mul M N).1, φ (mat2Mul M N).2.1, φ (mat2Mul M N).2.2.1, φ (mat2Mul M N).2.2.2) =
        mat2Mul (φ M.1, φ M.2.1, φ M.2.2.1, φ M.2.2.2)
          (φ N.1, φ N.2.1, φ N.2.2.1, φ N.2.2.2) := by
      rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
      simp only [mat2Mul, hφ_add, hφ_mul]
    refine ⟨?_, ?_, ?_⟩
    · simp only [twistedConj, hφ1, hφ0]
      rw [mat2Mul_one_right, hPP]
    · intro M N hM hN
      constructor
      · unfold twistedConj
        rw [hφ_mat_mul, ← mat2Mul_assoc,
          show mat2Mul P (φ M.1, φ M.2.1, φ M.2.2.1, φ M.2.2.2) =
            mat2Mul (mat2Mul (mat2Mul P (φ M.1, φ M.2.1, φ M.2.2.1, φ M.2.2.2)) P_inv) P by
            rw [mat2Mul_assoc, hP_invP, mat2Mul_one_right]]
        change mat2Mul (mat2Mul (mat2Mul (twistedConj P P_inv φ M) P)
          (φ N.1, φ N.2.1, φ N.2.2.1, φ N.2.2.2)) P_inv = mat2Mul M N
        rw [hM, mat2Mul_assoc, mat2Mul_assoc, ← mat2Mul_assoc P]
        change mat2Mul M (twistedConj P P_inv φ N) = mat2Mul M N
        rw [hN]
      · unfold twistedConj
        simp only [hφ_add]
        let φM : R × R × R × R := (φ M.1, φ M.2.1, φ M.2.2.1, φ M.2.2.2)
        let φN : R × R × R × R := (φ N.1, φ N.2.1, φ N.2.2.1, φ N.2.2.2)
        have haddL := mat2Mul_add_left P φM φN
        have haddR := mat2Mul_add_right (mat2Mul P φM) (mat2Mul P φN) P_inv
        change mat2Mul (mat2Mul P (φM.1 + φN.1, φM.2.1 + φN.2.1, φM.2.2.1 + φN.2.2.1, φM.2.2.2 + φN.2.2.2)) P_inv =
          (M.1 + N.1, M.2.1 + N.2.1, M.2.2.1 + N.2.2.1, M.2.2.2 + N.2.2.2)
        rw [haddL, haddR]
        change ((twistedConj P P_inv φ M).1 + (twistedConj P P_inv φ N).1,
          (twistedConj P P_inv φ M).2.1 + (twistedConj P P_inv φ N).2.1,
          (twistedConj P P_inv φ M).2.2.1 + (twistedConj P P_inv φ N).2.2.1,
          (twistedConj P P_inv φ M).2.2.2 + (twistedConj P P_inv φ N).2.2.2) =
          (M.1 + N.1, M.2.1 + N.2.1, M.2.2.1 + N.2.2.1, M.2.2.2 + N.2.2.2)
        rw [hM, hN]
    · intro M hM
      let φM : R × R × R × R := (φ M.1, φ M.2.1, φ M.2.2.1, φ M.2.2.2)
      constructor
      · have htr : mat2Trace M = mat2Trace φM := by
          calc mat2Trace M
              = mat2Trace (mat2Mul (mat2Mul P φM) P_inv) := by rw [← hM]; rfl
            _ = mat2Trace (mat2Mul P_inv (mat2Mul P φM)) := mat2Trace_mul_comm _ _
            _ = mat2Trace (mat2Mul (mat2Mul P_inv P) φM) := by rw [← mat2Mul_assoc]
            _ = mat2Trace φM := by rw [hP_invP, mat2Mul_one_left]
        calc φ (mat2Trace M)
            = mat2Trace φM := by simp only [mat2Trace, φM, hφ_add]
          _ = mat2Trace M := htr.symm
      · have hdet1 : mat2Det P * mat2Det P_inv = 1 := by
          rw [← mat2Det_mul, hPP]
          simp only [mat2Det]
          ring
        have hdet : mat2Det M = mat2Det φM := by
          calc mat2Det M
              = mat2Det (mat2Mul (mat2Mul P φM) P_inv) := by rw [← hM]; rfl
            _ = mat2Det P * mat2Det φM * mat2Det P_inv := by rw [mat2Det_mul, mat2Det_mul]
            _ = (mat2Det P * mat2Det P_inv) * mat2Det φM := by ring
            _ = mat2Det φM := by rw [hdet1, one_mul]
        calc φ (mat2Det M)
            = mat2Det φM := by simp only [mat2Det, φM, map_sub_of_add hφ_add, hφ_mul]
          _ = mat2Det M := hdet.symm
  · intro R _ σ _ hσ_add hσ_mul
    constructor
    · rintro ⟨a, b, c, d⟩
      simp only [twistedConj, mat2Mul, Prod.mk.injEq]
      have h1 : 1 * σ a + 0 * σ c = σ a := by ring
      have h2 : 1 * σ b + 0 * σ d = σ b := by ring
      have h3 : 0 * σ a + -1 * σ c = -σ c := by ring
      have h4 : 0 * σ b + -1 * σ d = -σ d := by ring
      simp only [h1, h2, h3, h4]
      have h5 : σ a * 1 + σ b * 0 = σ a := by ring
      have h6 : σ a * 0 + σ b * -1 = -σ b := by ring
      have h7 : -σ c * 1 + -σ d * 0 = -σ c := by ring
      have h8 : -σ c * 0 + -σ d * -1 = σ d := by ring
      simp only [h5, h6, h7, h8]
      constructor
      · rintro ⟨ha, hb, hc, hd⟩
        exact ⟨ha, neg_eq_iff_eq_neg.mp hb, neg_eq_iff_eq_neg.mp hc, hd⟩
      · rintro ⟨ha, hb, hc, hd⟩
        exact ⟨ha, neg_eq_iff_eq_neg.mpr hb, neg_eq_iff_eq_neg.mpr hc, hd⟩
    · intro y f hσy hy2
      constructor
      · rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ ⟨c1, c2, c3, c4⟩
        simp only [ramOrderMul, Prod.mk.injEq]
        refine ⟨by ring, by ring, by ring, by ring⟩
      · rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [mat2Mul, ramOrderMul, Prod.mk.injEq]
          rw [← hy2]
          refine ⟨by ring, by ring, by ring, by ring⟩
        · simp only [mat2Det]
          rw [← hy2]
          ring
        · intro ha1 ha2 ha3 ha4
          simp only [twistedConj, mat2Mul, hσ_mul, hσy, ha1, ha2, ha3, ha4, Prod.mk.injEq]
          refine ⟨by ring, by ring, by ring, by ring⟩
