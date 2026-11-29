import OMAStatements.S_mo_481863

-- Problem: MO 481863 disproof: [[X,Y],[Y,1-X]] over R[X,Y], a sign change on the circle of rank-one projections
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_481863.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO481863

open MvPolynomial

abbrev Poly := MvPolynomial (Fin 2) ℝ

noncomputable def M : Matrix (Fin 2) (Fin 2) Poly :=
  !![X 0, X 1; X 1, 1 - X 0]

theorem entries_span :
    Ideal.span (Set.range (fun p : Fin 2 × Fin 2 => M p.1 p.2)) = ⊤ := by
  let I := Ideal.span (Set.range (fun p : Fin 2 × Fin 2 => M p.1 p.2))
  have h₀ : M 0 0 ∈ I := Ideal.subset_span ⟨(0, 0), rfl⟩
  have h₁ : M 1 1 ∈ I := Ideal.subset_span ⟨(1, 1), rfl⟩
  change (X 0 : Poly) ∈ I at h₀
  change (1 - X 0 : Poly) ∈ I at h₁
  apply I.eq_top_iff_one.mpr
  simpa using I.add_mem h₁ h₀

noncomputable def point (t : ℝ) : Fin 2 → ℝ :=
  ![Real.cos t ^ 2, Real.cos t * Real.sin t]

noncomputable def factor (a : Fin 2 → Poly) (t : ℝ) : ℝ :=
  eval (point t) (a 0) * Real.cos t + eval (point t) (a 1) * Real.sin t

theorem factorization (a b : Fin 2 → Poly) (t : ℝ) :
    eval (point t) (dotProduct a (M.mulVec b)) = factor a t * factor b t := by
  have hexp : dotProduct a (M.mulVec b) =
      a 0 * (X 0 * b 0 + X 1 * b 1) + a 1 * (X 1 * b 0 + (1 - X 0) * b 1) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rfl
  rw [hexp]
  simp only [factor, map_add, map_mul, map_sub, map_one, eval_X]
  rw [show point t 0 = Real.cos t ^ 2 from rfl,
    show point t 1 = Real.cos t * Real.sin t from rfl]
  rw [show 1 - Real.cos t ^ 2 = Real.sin t ^ 2 by linarith [Real.sin_sq_add_cos_sq t]]
  ring

theorem factor_continuous (a : Fin 2 → Poly) : Continuous (factor a) := by
  have hp : Continuous point := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Real.continuous_cos.pow 2
    · exact Real.continuous_cos.mul Real.continuous_sin
  exact (((a 0).continuous_eval.comp hp).mul Real.continuous_cos).add
    (((a 1).continuous_eval.comp hp).mul Real.continuous_sin)

theorem factor_zero (a : Fin 2 → Poly) : ∃ t : ℝ, factor a t = 0 := by
  have he : factor a Real.pi = -factor a 0 := by simp [factor, point]
  have hc := (factor_continuous a).continuousOn (s := Set.Icc 0 Real.pi)
  have hz : (0 : ℝ) ∈ factor a '' Set.Icc 0 Real.pi := by
    rcases le_total (factor a 0) 0 with h | h
    · apply intermediate_value_Icc Real.pi_pos.le hc
      exact ⟨h, by linarith⟩
    · apply intermediate_value_Icc' Real.pi_pos.le hc
      exact ⟨by linarith, h⟩
  obtain ⟨t, _, ht⟩ := hz
  exact ⟨t, ht⟩

end MO481863

open MO481863 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481863.main) := by
  intro claim
  obtain ⟨a, b, hab⟩ := claim ℝ 2 2 2 M entries_span
  obtain ⟨t, ht⟩ := factor_zero a
  have h := factorization a b t
  rw [hab, map_one, ht, zero_mul] at h
  exact one_ne_zero h
