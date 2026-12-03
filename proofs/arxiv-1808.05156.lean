import OMAStatements.S_arxiv_1808_05156

open Matrix OMA.S_arxiv_1808_05156

namespace OMA.X_arxiv_1808_05156

private theorem det_transition (p q : ℝ) : (transition p q).det = p*q := by
  simp [transition, Matrix.det_fin_two_of]
  ring

private theorem decoded_step (p q y z d c : ℝ) :
    transition p q *ᵥ ![y,z] + ![(1-p*(1-c))*d,d] =
      ![mix p (y+c*d) (mix q z y+d), mix q z y+d] := by
  funext i
  fin_cases i <;>
    simp [transition, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mix] <;> ring

end OMA.X_arxiv_1808_05156

open OMA.X_arxiv_1808_05156

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05156.main := by
  intro n ψ ϕ φ k d s hψ hϕ t j
  let B := basis ψ ϕ
  let u := stored n ψ ϕ φ k d s j
  let b := basic n ψ ϕ φ k d s j
  have hB (t : ℕ) : IsUnit (B t).det := by
    induction t with
    | zero => simp [B, basis]
    | succ t ih =>
      change IsUnit ((transition (ψ (t+1)) (ϕ t) * B t).det)
      rw [Matrix.det_mul, det_transition]
      exact (isUnit_iff_ne_zero.mpr (mul_ne_zero (hψ _) (hϕ _))).mul ih
  have hdec (t : ℕ) : B t *ᵥ u t = ![mix (ψ t) (b t).1 (b t).2, (b t).2] := by
    induction t with
    | zero =>
      simp [B, u, b, basic, stored, basis, mix]
      ring
    | succ t ih =>
      let D := if j = k t then d t else 0
      let v : Fin 2 → ℝ := ![(1-ψ (t+1)*(1-(n : ℝ)*φ t))*D,D]
      change B (t+1) *ᵥ (u t + (B (t+1))⁻¹ *ᵥ v) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hB _), Matrix.one_mulVec]
      change (transition _ _ * B t) *ᵥ u t + v = _
      rw [← Matrix.mulVec_mulVec, ih]
      exact decoded_step _ _ _ _ _ _
  dsimp only
  change (((B t *ᵥ u t) 0 - (1-ψ t)*(B t *ᵥ u t) 1) / ψ t = (b t).1) ∧
    (B t *ᵥ u t) 0 = mix (ψ t) (b t).1 (b t).2 ∧ (B t *ᵥ u t) 1 = (b t).2 ∧
    mix (ϕ t) ((B t *ᵥ u t) 1) ((B t *ᵥ u t) 0) = mix (ϕ t) (b t).2 (mix (ψ t) (b t).1 (b t).2)
  rw [hdec]
  refine ⟨?_,rfl,rfl,rfl⟩
  change (mix (ψ t) (b t).1 (b t).2 - (1-ψ t)*(b t).2) / ψ t = (b t).1
  apply (div_eq_iff (hψ t)).mpr
  unfold mix
  ring
