import OMAStatements.S_arxiv_2203_01487
import Mathlib

-- Problem: logarithmic Voronoi cells of Gaussian models (arXiv 2203.01487, Prop. 4, Cor. 10)
-- Convexity: each cell is the positive definite cone cut by affine half-spaces in S.
-- One-dimensional model: with Sig⁻¹ = c K, ℓ_n = (n/2)(m log c - c tr(S K)) + const, maximised
-- over c > 0 exactly at c = m / tr(S K); this uses log x ≤ x - 1 with equality only at x = 1.

namespace OMA.P2203_01487

open OMA.S_arxiv_2203_01487

theorem key {m : ℕ} (n : ℕ) (K S T : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (hc : 0 < c)
    (hK : K.PosDef) (hT : IsUnit T.det) (hTi : T⁻¹ = c • K) :
    logLik n T S =
      ((n : ℝ) / 2) * ((m : ℝ) * Real.log c - c * (S * K).trace) +
        ((n : ℝ) / 2) * Real.log K.det := by
  have hdK : 0 < K.det := hK.det_pos
  have h1 : T⁻¹.det * T.det = 1 := Matrix.det_nonsing_inv_mul_det T hT
  rw [hTi, Matrix.det_smul, Fintype.card_fin] at h1
  have hdT : T.det = (c ^ m * K.det)⁻¹ := by
    exact eq_inv_of_mul_eq_one_right h1
  unfold logLik
  rw [hdT, hTi, Real.log_inv, Real.log_mul (by positivity) hdK.ne', Real.log_pow,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem inv_eq {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (hK : K.PosDef) (c : ℝ) (hc : 0 < c) :
    ((1 / c) • K⁻¹)⁻¹ = c • K := by
  apply Matrix.inv_eq_left_inv
  have hu : IsUnit K.det := hK.det_pos.ne'.isUnit
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv K hu]
  rw [show c * (1 / c) = 1 by field_simp, one_smul]

end OMA.P2203_01487

open OMA.S_arxiv_2203_01487 OMA.P2203_01487 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_01487.main := by
  intro m n hn
  refine ⟨?_, ?_⟩
  · intro Θ Sig _ _ S1 hS1 S2 hS2 a b ha hb hab
    refine ⟨?_, fun T hT => ?_⟩
    · rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hS2.1
      rcases hb.eq_or_lt with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1
        simpa using hS1.1
      exact (hS1.1.smul ha').add (hS2.1.smul hb')
    · have h1 := hS1.2 T hT
      have h2 := hS2.2 T hT
      unfold logLik at *
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul] at *
      have e1 := mul_le_mul_of_nonneg_left h1 ha
      have e2 := mul_le_mul_of_nonneg_left h2 hb
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith
  · intro K lam hK hlam
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · ext S
      simp only [logVor, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hS, -⟩
        exact ⟨hS, by simp [Matrix.trace]⟩
      · rintro ⟨hS, -⟩
        refine ⟨hS, fun T _ => le_of_eq ?_⟩
        rw [Subsingleton.elim T ((1 / lam) • K⁻¹)]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hn2 : (0 : ℝ) < (n : ℝ) / 2 := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    have pd_c : ∀ c : ℝ, 0 < c → ((1 / c) • K⁻¹).PosDef := fun c hc =>
      hK.inv.smul (by positivity)
    have mem : ∀ c : ℝ, 0 < c → (1 / c) • K⁻¹ ∈ concentrationModel K := fun c hc =>
      ⟨pd_c c hc, c, inv_eq K hK c hc⟩
    have cpos : ∀ T ∈ concentrationModel K, ∃ c : ℝ, 0 < c ∧ IsUnit T.det ∧ T⁻¹ = c • K := by
      rintro T ⟨hTpd, c, hTi⟩
      refine ⟨c, ?_, hTpd.det_pos.ne'.isUnit, hTi⟩
      have hTinv := hTpd.inv
      rw [hTi, Matrix.posDef_iff_dotProduct_mulVec] at hTinv
      have hK2 := (Matrix.posDef_iff_dotProduct_mulVec.1 hK).2
      have hx : (fun _ : Fin m => (1 : ℝ)) ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hm⟩
        simp at this
      have q1 := hTinv.2 hx
      have q2 := hK2 hx
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at q1
      exact (pos_iff_pos_of_mul_pos q1).2 q2
    ext S
    simp only [logVor, Set.mem_setOf_eq]
    have hL0 := key n K S ((1 / lam) • K⁻¹) lam hlam hK (pd_c lam hlam).det_pos.ne'.isUnit
      (inv_eq K hK lam hlam)
    constructor
    · rintro ⟨hS, hall⟩
      refine ⟨hS, ?_⟩
      have hle : ∀ c : ℝ, 0 < c →
          (m : ℝ) * Real.log c - c * (S * K).trace ≤
            (m : ℝ) * Real.log lam - lam * (S * K).trace := by
        intro c hc
        have h := hall _ (mem c hc)
        rw [key n K S _ c hc hK (pd_c c hc).det_pos.ne'.isUnit (inv_eq K hK c hc), hL0] at h
        have h' : ((n : ℝ) / 2) * ((m : ℝ) * Real.log c - c * (S * K).trace) ≤
            ((n : ℝ) / 2) * ((m : ℝ) * Real.log lam - lam * (S * K).trace) := by linarith
        exact le_of_mul_le_mul_left h' hn2
      have ht : 0 < (S * K).trace := by
        by_contra hneg
        push_neg at hneg
        have h := hle (2 * lam) (by positivity)
        rw [Real.log_mul two_ne_zero hlam.ne'] at h
        have := Real.log_pos one_lt_two
        nlinarith
      have h := hle ((m : ℝ) / (S * K).trace) (by positivity)
      rw [div_mul_cancel₀ _ ht.ne'] at h
      have hx : 0 < lam * (S * K).trace / m := by positivity
      have hmt : (m : ℝ) / (S * K).trace = lam / (lam * (S * K).trace / m) := by
        field_simp
      rw [hmt, Real.log_div hlam.ne' hx.ne'] at h
      have hlt : lam * (S * K).trace = m * (lam * (S * K).trace / m) := by
        field_simp
      have hx1 : lam * (S * K).trace / m = 1 := by
        by_contra hne
        have := Real.log_lt_sub_one_of_pos hx hne
        nlinarith
      field_simp at hx1
      field_simp
      linarith
    · rintro ⟨hS, ht⟩
      refine ⟨hS, fun T hT => ?_⟩
      obtain ⟨c, hc, hu, hTi⟩ := cpos T hT
      rw [key n K S T c hc hK hu hTi, hL0]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hc hlam)
      rw [Real.log_div hc.ne' hlam.ne'] at hlog
      have e : c * (S * K).trace = m * (c / lam) := by rw [ht]; ring
      have e2 : lam * (S * K).trace = m := by rw [ht]; field_simp
      have hineq : (m : ℝ) * Real.log c - c * (S * K).trace ≤
          (m : ℝ) * Real.log lam - lam * (S * K).trace := by
        rw [e, e2]; nlinarith
      have := mul_le_mul_of_nonneg_left hineq hn2.le
      linarith
