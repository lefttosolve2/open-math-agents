import OMAStatements.S_arxiv_2507_15589

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15589.main := by
  intro Ω _ μ _ N X p r hN hr hX h01 hp
  let E := {w : Ω | r * (N : ℝ) ≤ ∑ i, X i w}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (Finset.measurable_sum _ fun i _ => hX i)
  have hXi (i : Fin N) : X i = indicator {w | X i w = 1} (fun _ => 1) := by
    funext w
    rcases h01 i w with h|h <;> simp [h]
  have hs (i : Fin N) : MeasurableSet {w | X i w = 1} :=
    measurableSet_eq_fun (hX i) measurable_const
  have hint (i : Fin N) : Integrable (X i) μ := by
    rw [hXi i]
    exact (integrable_const _).indicator (hs i)
  have hsum : Integrable (fun w => ∑ i, X i w) μ :=
    integrable_finsetSum _ fun i _ => hint i
  have hbound (w : Ω) : (∑ i, X i w) ≤ r*N + E.indicator (fun _ => (N : ℝ)) w := by
    by_cases hw : w ∈ E
    · rw [indicator_of_mem hw]
      calc
        _ ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by
          rcases h01 i w with h|h <;> simp [h])
        _ = N := by simp
        _ ≤ r*N+N := le_add_of_nonneg_left (mul_nonneg hr (Nat.cast_nonneg _))
    · rw [indicator_of_notMem hw,add_zero]
      exact le_of_lt (lt_of_not_ge hw)
  have hupper := integral_mono hsum
    ((integrable_const _).add ((integrable_const _).indicator hE)) hbound
  rw [integral_add' (integrable_const _) ((integrable_const _).indicator hE),
    integral_indicator_const _ hE, integral_const] at hupper
  have hlower : (N : ℝ)*p ≤ ∫ w, (∑ i, X i w) ∂μ := by
    rw [integral_finsetSum _ (fun i _ => hint i)]
    calc
      (N : ℝ)*p = ∑ _ : Fin N, p := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by
        rw [hXi i, integral_indicator_const 1 (hs i), smul_eq_mul, mul_one]
        exact hp i)
  change p-r ≤ μ.real E
  simp only [probReal_univ, one_smul, smul_eq_mul] at hupper
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply le_of_mul_le_mul_right _ hNp
  linarith [hlower.trans hupper]
