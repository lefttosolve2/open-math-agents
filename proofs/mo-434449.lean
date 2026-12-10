import OMAStatements.S_mo_434449
import Mathlib

open OMA.S_mo_434449
open scoped ENNReal

namespace OMA_Helpers

private theorem general {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A I P J : H →L[ℝ] H)
    (hA : IsSelfAdjoint A) (pos : ∀ x : H, x ≠ 0 → 0 < inner ℝ (A x) x)
    (hP : IsSelfAdjoint P) (hPP : P * P = P) (hAI : A * I = 1)
    (hPJ : P * J = J) (hJP : J * P = J) (hPAJ : (P * A * P) * J = P) :
    (∀ u : H, inner ℝ (A (I (P u) - J (P u))) (I (P u) - J (P u)) =
      inner ℝ (I (P u)) (P u) - inner ℝ (J (P u)) (P u)) ∧
    (∀ u : H, inner ℝ (J (P u)) (P u) ≤ inner ℝ (I (P u)) (P u)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ u : H,
      inner ℝ ((P - t • (P * I * P)) u) u ≤ inner ℝ ((P - t • J) u) u) ∧
    ((∀ u : H, inner ℝ (J (P u)) (P u) = inner ℝ (I (P u)) (P u)) ↔ P * A = A * P) := by
  have sA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y) := by
    exact (ContinuousLinearMap.eq_adjoint_iff A A).mp hA.adjoint_eq.symm
  have sP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y) := by
    exact (ContinuousLinearMap.eq_adjoint_iff P P).mp hP.adjoint_eq.symm
  have pp (x : H) : P (P x) = P x := DFunLike.congr_fun hPP x
  have ai (x : H) : A (I x) = x := DFunLike.congr_fun hAI x
  have pj (x : H) : P (J x) = J x := DFunLike.congr_fun hPJ x
  have jp (x : H) : J (P x) = J x := DFunLike.congr_fun hJP x
  have paj (x : H) : P (A (J x)) = P x := by
    have h : P (A (P (J x))) = P x := DFunLike.congr_fun hPAJ x
    rwa [pj] at h
  have energy (u : H) : inner ℝ (A (I (P u) - J (P u))) (I (P u) - J (P u)) =
      inner ℝ (I (P u)) (P u) - inner ℝ (J (P u)) (P u) := by
    have hc : inner ℝ (A (J (P u))) (J (P u)) = inner ℝ (P u) (J (P u)) := by
      calc
        _ = inner ℝ (A (J (P u))) (P (J (P u))) := by rw [pj]
        _ = _ := by rw [← sP, paj, pp]
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ai, hc,
      sA (J (P u)) (I (P u)), ai, real_inner_comm (I (P u)) (P u)]
    ring
  have bound (u : H) : inner ℝ (J (P u)) (P u) ≤ inner ℝ (I (P u)) (P u) := by
    have h : 0 ≤ inner ℝ (A (I (P u) - J (P u))) (I (P u) - J (P u)) := by
      by_cases hz : I (P u) - J (P u) = 0
      · simp [hz]
      · exact le_of_lt (pos _ hz)
    exact sub_nonneg.mp (energy u ▸ h)
  have injA : Function.Injective A := by
    intro x y h
    by_contra hn
    have hp := pos (x - y) (sub_ne_zero.mpr hn)
    rw [map_sub, h, sub_self, inner_zero_left] at hp
    exact (lt_irrefl 0) hp
  refine ⟨energy, bound, ?_, ?_⟩
  · intro t ht u
    have hj : inner ℝ (J u) u = inner ℝ (J (P u)) (P u) := by
      rw [jp, ← sP, pj]
    change inner ℝ (P u - t • P (I (P u))) u ≤ inner ℝ (P u - t • J u) u
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, sP (I (P u)) u, hj]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (bound u) ht) _
  constructor
  · intro he
    have hEq (u : H) : I (P u) = J (P u) := by
      apply sub_eq_zero.mp
      by_contra hn
      have hp := pos _ hn
      rw [energy, he, sub_self] at hp
      exact (lt_irrefl 0) hp
    have ia (x : H) : I (A x) = x := injA (ai (A x))
    have sI (x y : H) : inner ℝ (I x) y = inner ℝ x (I y) := by
      simpa only [ai] using (sA (I x) (I y)).symm
    have pip (x : H) : P (I (P x)) = I (P x) := by rw [hEq, pj]
    have ip (x : H) : I (P x) = P (I x) := by
      apply ext_inner_right ℝ
      intro y
      calc
        _ = inner ℝ (P (I (P x))) y := by rw [pip]
        _ = inner ℝ x (P (I (P y))) := by
          rw [sP (I (P x)) y, sI (P x) (P y), sP x (I (P y))]
        _ = _ := by rw [pip, ← sI, ← sP]
    apply ContinuousLinearMap.ext
    intro x
    change P (A x) = A (P x)
    calc
      _ = A (I (P (A x))) := (ai _).symm
      _ = _ := by rw [ip, ia]
  · intro he u
    have comm (x : H) : P (A x) = A (P x) := DFunLike.congr_fun he x
    have h : A (J (P u)) = P u := by
      calc
        _ = A (P (J (P u))) := by rw [pj]
        _ = _ := by rw [← comm, paj, pp]
    rw [injA (h.trans (ai _).symm)]

private theorem coord (M : Matrix (Fin 2) (Fin 2) ℝ) (x : H2) (i : Fin 2) :
    (matToEnd2 M x) i = M i 0 * x 0 + M i 1 * x 1 := by
  change (Matrix.toLin' M (fun j => x j)) i = _
  rw [Matrix.toLin'_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem inner2 (x y : H2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_434449.main := by
  refine ⟨fun A I P J hA hp hP hPP hAI hPJ hJP hPAJ =>
    general A I P J hA hp hP hPP hAI hPJ hJP hPAJ, ?_, ?_⟩
  · intro H Ω _ _ _ _ μ w c hc P hP hPP A I J hA hp hAI hPJ hJP hPAJ
    dsimp
    have hb (u : H) := MeasureTheory.lintegral_mono (μ := μ) (f := fun ω =>
      w ω * ENNReal.ofReal (inner ℝ (P u) (P u) - c ω * inner ℝ (I ω (P u)) (P u)))
      (g := fun ω =>
      w ω * ENNReal.ofReal (inner ℝ (P u) (P u) - c ω * inner ℝ (J ω (P u)) (P u)))
      (fun ω => by
        have h := (general (A ω) (I ω) P (J ω) (hA ω) (hp ω) hP hPP
          (hAI ω) (hPJ ω) (hJP ω) (hPAJ ω)).2.1 u
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
          (sub_le_sub_left (mul_le_mul_of_nonneg_left h (hc ω)) _)) _)
    exact ⟨hb, fun hu h => lt_of_le_of_lt (hb hu) h⟩
  · have hJ : inner ℝ (opPBP2Inv (opP2 e0)) (opP2 e0) = 1 / 2 := by
      norm_num [inner2, coord, opPBP2Inv, opP2, e0]
    have hI : inner ℝ (opB2Inv (opP2 e0)) (opP2 e0) = 2 / 3 := by
      norm_num [inner2, coord, opB2Inv, opP2, e0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hJ, hI, by rw [hJ, hI]; norm_num, ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
      intro x y
      norm_num [inner2, coord, opB2]
      ring
    · intro x hx
      have hn : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra! h
        apply hx
        apply PiLp.ext
        intro i
        fin_cases i <;> simp [h.1, h.2]
      have h : 0 < (x 0)^2 + (x 1)^2 := by
        rcases hn with h | h
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
      norm_num [inner2, coord, opB2]
      nlinarith [sq_nonneg (x 0 + x 1)]
    · rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
      intro x y
      norm_num [inner2, coord, opP2]
    all_goals first
      | intro he
        have h := congrArg (fun T : H2 →L[ℝ] H2 => (T e0) 1) he
        norm_num [mul_apply_eq_comp, coord, opP2, opB2, e0] at h
      | apply ContinuousLinearMap.ext
        intro x
        apply PiLp.ext
        intro i
        fin_cases i <;>
          norm_num [mul_apply_eq_comp, one_apply_eq_self,
            coord, opP2, opB2, opB2Inv, opPBP2Inv] <;> ring
