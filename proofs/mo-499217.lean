import OMAStatements.S_mo_499217
import Mathlib

open OMA.S_mo_499217 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_499217.main := by
  intro n A B h o
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, m, q, r⟩ := h
  apply le_antisymm r
  by_contra! hlt
  let c : ℝ := (B⁻¹).trace / (n + 1 : ℕ)
  have k : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have p : 0 < c := div_pos q.inv.trace_pos k
  let _ : Invertible c := invertibleOfNonzero p.ne'
  have u : ((c • B)⁻¹).trace = (n + 1 : ℕ) := by
    rw [Matrix.inv_smul B c (B.isUnit_iff_isUnit_det.mp q.isUnit),
      Matrix.trace_smul, invOf_eq_inv, smul_eq_mul]
    change ((B⁻¹).trace / ((n + 1 : ℕ) : ℝ))⁻¹ * (B⁻¹).trace = _
    rw [inv_div, div_mul_cancel₀ _ q.inv.trace_pos.ne']
  have f : Feasible (c • A) (c • B) := by
    refine ⟨⟨fun i => c * a i, ?_⟩, ⟨fun i => c * b i, ?_⟩,
      ?_, q.smul p, u.le⟩
    · intro i j
      by_cases h : i ≤ j <;> simp [Matrix.smul_apply, ha, smul_eq_mul, h]
    · intro i j
      simp [Matrix.smul_apply, smul_eq_mul, hb]
    · simpa only [smul_sub] using m.smul p.le
  have g : A.PosDef := by simpa [add_comm B (A - B)] using q.add_posSemidef m
  have one : (fun _ : Fin (n+1) => (1 : ℝ)) ≠ 0 := by
    intro h
    simpa using congrFun h (0 : Fin (n+1))
  have pos : 0 < objective A := by
    unfold objective
    apply div_pos _ k
    simpa [dotProduct, Matrix.mulVec] using g.dotProduct_mulVec_pos one
  have lt : objective (c • A) < objective A := by
    have := mul_lt_mul_of_pos_right ((div_lt_one k).2 hlt) pos
    simpa only [objective, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      mul_div_assoc, one_mul] using this
  exact (not_lt_of_ge (o _ _ f)) lt
