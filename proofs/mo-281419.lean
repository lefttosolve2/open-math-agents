import OMAStatements.S_mo_281419

namespace B6mo281419

open OMA.S_mo_281419 Matrix

theorem step_eq (P : Matrix (Fin 1) (Fin 1) ℝ) :
    kalmanStep (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 P = P + 1 := by
  simp [kalmanStep]

theorem iter_eq (t : ℕ) :
    (kalmanStep (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1)^[t] 1 =
      ((t : ℝ) + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, step_eq]
    ext i j
    fin_cases i; fin_cases j
    simp

end B6mo281419

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281419.main) := by
  intro h
  have key := h 1 1 1 1 0 1 1 Matrix.PosDef.one Matrix.PosDef.one Matrix.PosDef.one (by
    intro μ v hv hμ
    have h1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ)) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [h1, Matrix.one_mulVec] at hμ
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hv (funext hcon)
    have := congrFun hμ i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have hμ1 : μ = 1 := by
      have : (1 - μ) * v i = 0 := by linear_combination this
      rcases mul_eq_zero.1 this with h | h
      · linear_combination -h
      · exact absurd h hi
    simp [hμ1])
  obtain ⟨P, -, hP⟩ := key
  simp only [B6mo281419.iter_eq] at hP
  have h2 : Filter.Tendsto (fun t : ℕ => (((t : ℝ) + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0)
      Filter.atTop (nhds (P 0 0)) := by
    have := ((continuous_apply 0).comp (continuous_apply 0)).continuousAt.tendsto.comp hP
    exact this
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
  have h3 : Filter.Tendsto (fun t : ℕ => (t : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact not_tendsto_atTop_of_tendsto_nhds h2 h3
