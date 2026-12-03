import OMAStatements.S_mo_79854

open OMA.S_mo_79854
open MeasureTheory Filter
open scoped Topology

private lemma pow_entry_bounds {X : Type*} [PseudoMetricSpace X] (x : ℕ → X)
    {D : ℝ} (hD : 0 ≤ D) (diam : ∀ a b : X, dist a b ≤ D) (n : ℕ) :
    ∀ k (i j : Fin (n + 1)),
      0 ≤ ((scaled x (n + 1)) ^ (k + 1)) i j ∧
      ((scaled x (n + 1)) ^ (k + 1)) i j ≤ D ^ (k + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  intro k
  induction k with
  | zero =>
    intro i j
    change 0 ≤ ((scaled x (n + 1)) ^ 1) i j ∧
      ((scaled x (n + 1)) ^ 1) i j ≤ D ^ 1 / ((n + 1 : ℕ) : ℝ)
    rw [pow_one, pow_one]
    exact ⟨div_nonneg dist_nonneg (le_of_lt hn_pos),
      div_le_div_of_nonneg_right (diam _ _) (le_of_lt hn_pos)⟩
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    constructor
    · refine Finset.sum_nonneg fun m _ => ?_
      exact mul_nonneg (ih i m).1 (div_nonneg dist_nonneg (le_of_lt hn_pos))
    · calc
        ∑ m : Fin (n + 1), ((scaled x (n + 1)) ^ (k + 1)) i m * scaled x (n + 1) m j
            ≤ ∑ _m : Fin (n + 1), (D ^ (k + 1) / ((n + 1 : ℕ) : ℝ)) * (D / ((n + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun m _ => ?_
              refine mul_le_mul (ih i m).2
                (div_le_div_of_nonneg_right (diam _ _) (le_of_lt hn_pos))
                (div_nonneg dist_nonneg (le_of_lt hn_pos))
                (div_nonneg (pow_nonneg hD _) (le_of_lt hn_pos))
        _ = ((n + 1 : ℕ) : ℝ) * ((D ^ (k + 1) / ((n + 1 : ℕ) : ℝ)) * (D / ((n + 1 : ℕ) : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ = D ^ (k + 2) / ((n + 1 : ℕ) : ℝ) := by
              have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hn_pos
              rw [pow_succ]
              field_simp
              ring

theorem OMA.solution : type_of% @OMA.S_mo_79854.main := by
  intro X _ Ω _ μ _ sample D hD diam p hint
  have hlow : ∀ n : ℕ, 0 ≤ ∫ ω, ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace / (n + 1 : ℕ) ∂μ := by
    intro n
    refine integral_nonneg fun ω => ?_
    refine div_nonneg ?_ (by positivity)
    unfold Matrix.trace Matrix.diag
    exact Finset.sum_nonneg fun i _ => (pow_entry_bounds (sample ω) hD diam n p i i).1
  have hhigh : ∀ n : ℕ,
      ∫ ω, ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace / (n + 1 : ℕ) ∂μ ≤
        D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpt : ∀ ω, ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace / (n + 1 : ℕ) ≤
        D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) := by
      intro ω
      have htr : ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace ≤ D ^ (p + 1) := by
        unfold Matrix.trace Matrix.diag
        calc
          ∑ i : Fin (n + 1), ((scaled (sample ω) (n + 1)) ^ (p + 1)) i i
              ≤ ∑ _i : Fin (n + 1), D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) :=
                Finset.sum_le_sum fun i _ => (pow_entry_bounds (sample ω) hD diam n p i i).2
          _ = ((n + 1 : ℕ) : ℝ) * (D ^ (p + 1) / ((n + 1 : ℕ) : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = D ^ (p + 1) := mul_div_cancel₀ _ (ne_of_gt hn_pos)
      exact div_le_div_of_nonneg_right htr (le_of_lt hn_pos)
    calc
      ∫ ω, ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace / (n + 1 : ℕ) ∂μ
          ≤ ∫ _ω, D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) ∂μ :=
            integral_mono (hint n) (integrable_const _) hpt
      _ = D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) := by simp
  have htend_hi : Tendsto (fun n : ℕ => D ^ (p + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_hi hlow hhigh
