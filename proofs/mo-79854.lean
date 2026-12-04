import OMAStatements.S_mo_79854

namespace OMA.P_mo_79854

open OMA.S_mo_79854 MeasureTheory Filter
open scoped Topology

theorem solution : type_of% @OMA.S_mo_79854.main := by
  intro X _ Ω _ μ _ sample D hD diam p hint
  have hentry_bound : ∀ (x : ℕ → X) (n k : ℕ) (i j : Fin (n + 1)),
      0 ≤ ((scaled x (n + 1)) ^ (k + 1)) i j ∧
      ((scaled x (n + 1)) ^ (k + 1)) i j ≤ D ^ (k + 1) / ((n + 1 : ℕ) : ℝ) := by
    intro x n k
    induction k with
    | zero =>
      intro i j
      rw [zero_add, pow_one, pow_one]
      unfold scaled
      have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      refine ⟨div_nonneg dist_nonneg hn.le, ?_⟩
      exact div_le_div_of_nonneg_right (diam (x i) (x j)) hn.le
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      refine ⟨Finset.sum_nonneg fun l _ =>
        mul_nonneg (ih i l).1 (div_nonneg dist_nonneg hn.le), ?_⟩
      calc (∑ l : Fin (n + 1), ((scaled x (n + 1)) ^ (k + 1)) i l * scaled x (n + 1) l j)
          ≤ ∑ _l : Fin (n + 1), (D ^ (k + 1) / ((n + 1 : ℕ) : ℝ)) * (D / ((n + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun l _ => ?_
            refine mul_le_mul (ih i l).2
              (div_le_div_of_nonneg_right (diam (x l) (x j)) hn.le)
              (div_nonneg dist_nonneg hn.le) (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) * ((D ^ (k + 1) / ((n + 1 : ℕ) : ℝ)) * (D / ((n + 1 : ℕ) : ℝ))) := by
            simp
        _ = D ^ (k + 2) / ((n + 1 : ℕ) : ℝ) := by
            have hn' : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hn']
            ring
  have hpt_nonneg : ∀ (n : ℕ) (ω : Ω),
      0 ≤ ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace / ((n + 1 : ℕ) : ℝ) := by
    intro n ω
    refine div_nonneg ?_ (by positivity)
    rw [Matrix.trace]
    exact Finset.sum_nonneg fun i _ => (hentry_bound (sample ω) n p i i).1
  have hpt_upper : ∀ (n : ℕ) (ω : Ω),
      ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace / ((n + 1 : ℕ) : ℝ) ≤
        D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) := by
    intro n ω
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    refine div_le_div_of_nonneg_right ?_ hn.le
    rw [Matrix.trace]
    calc (∑ i : Fin (n + 1), ((scaled (sample ω) (n + 1)) ^ (p + 1)) i i)
        ≤ ∑ _i : Fin (n + 1), (D ^ (p + 1) / ((n + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun i _ => (hentry_bound (sample ω) n p i i).2
      _ = ((n + 1 : ℕ) : ℝ) * (D ^ (p + 1) / ((n + 1 : ℕ) : ℝ)) := by simp
      _ = D ^ (p + 1) := by
          have hn' : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hn']
  have hint_nonneg : ∀ n : ℕ,
      0 ≤ ∫ ω, ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace / ((n + 1 : ℕ) : ℝ) ∂μ :=
    fun n => integral_nonneg (hpt_nonneg n)
  have hint_upper : ∀ n : ℕ,
      (∫ ω, ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace / ((n + 1 : ℕ) : ℝ) ∂μ) ≤
        D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) := by
    intro n
    have h1 := integral_mono (hint n) (integrable_const (D ^ (p + 1) / ((n + 1 : ℕ) : ℝ)))
      (hpt_upper n)
    simpa [integral_const] using h1
  have hlim : Tendsto (fun n : ℕ => D ^ (p + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := D ^ (p + 1))).mul (tendsto_inv_atTop_zero.comp h1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hint_nonneg hint_upper

end OMA.P_mo_79854

theorem OMA.solution : type_of% @OMA.S_mo_79854.main :=
  OMA.P_mo_79854.solution
