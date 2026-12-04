import OMAStatements.S_mo_79854

-- Problem: Random distance matrices
-- Upstream: formal-conjectures statements/mo-79854.lean:0 (declaration OMA.S_mo_79854.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Filter
open scoped Topology

private lemma scaled_pow_entry_nonneg {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (m : ℕ) :
    ∀ k (i j : Fin m), 0 ≤ ((OMA.S_mo_79854.scaled x m) ^ (k + 1)) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    simpa [OMA.S_mo_79854.scaled] using div_nonneg dist_nonneg (Nat.cast_nonneg m)
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ =>
      mul_nonneg (ih i l) (div_nonneg dist_nonneg (Nat.cast_nonneg m))

private lemma scaled_pow_entry_le {X : Type*} [PseudoMetricSpace X] (x : ℕ → X)
    {m : ℕ} (hm : 0 < m) {D : ℝ} (hD : 0 ≤ D) (diam : ∀ a b : X, dist a b ≤ D) :
    ∀ k (i j : Fin m), ((OMA.S_mo_79854.scaled x m) ^ (k + 1)) i j ≤ D ^ (k + 1) / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  intro k
  induction k with
  | zero =>
    intro i j
    simpa [OMA.S_mo_79854.scaled] using div_le_div_of_nonneg_right (diam (x i) (x j)) hm'.le
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    calc
      ∑ l : Fin m, ((OMA.S_mo_79854.scaled x m) ^ (k + 1)) i l * OMA.S_mo_79854.scaled x m l j
        ≤ ∑ _l : Fin m, (D ^ (k + 1) / (m : ℝ)) * (D / (m : ℝ)) := by
          refine Finset.sum_le_sum fun l _ => ?_
          exact mul_le_mul (ih i l)
            (div_le_div_of_nonneg_right (diam (x l) (x j)) hm'.le)
            (div_nonneg dist_nonneg hm'.le) (by positivity)
      _ = D ^ (k + 2) / (m : ℝ) := by
          simp [pow_succ]
          field_simp

private lemma scaled_trace_bound {X : Type*} [PseudoMetricSpace X] (x : ℕ → X)
    {m : ℕ} (hm : 0 < m) {D : ℝ} (hD : 0 ≤ D) (diam : ∀ a b : X, dist a b ≤ D) (p : ℕ) :
    0 ≤ ((OMA.S_mo_79854.scaled x m) ^ (p + 1)).trace / (m : ℝ) ∧
    ((OMA.S_mo_79854.scaled x m) ^ (p + 1)).trace / (m : ℝ) ≤ D ^ (p + 1) / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have htr0 : 0 ≤ ((OMA.S_mo_79854.scaled x m) ^ (p + 1)).trace :=
    Finset.sum_nonneg fun i _ => scaled_pow_entry_nonneg x m p i i
  have htr1 : ((OMA.S_mo_79854.scaled x m) ^ (p + 1)).trace ≤ D ^ (p + 1) := by
    calc
      ((OMA.S_mo_79854.scaled x m) ^ (p + 1)).trace
        = ∑ i : Fin m, ((OMA.S_mo_79854.scaled x m) ^ (p + 1)) i i := rfl
      _ ≤ ∑ _i : Fin m, D ^ (p + 1) / (m : ℝ) :=
          Finset.sum_le_sum fun i _ => scaled_pow_entry_le x hm hD diam p i i
      _ = D ^ (p + 1) := by
          simp
          field_simp
  exact ⟨div_nonneg htr0 hm'.le, div_le_div_of_nonneg_right htr1 hm'.le⟩

theorem OMA.solution : type_of% @OMA.S_mo_79854.main := by
  intro X _ Ω _ μ _ sample D hD diam p _hint
  have hlim : Tendsto (fun n : ℕ ↦ D ^ (p + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (D ^ (p + 1))).comp (tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => ?_) (fun n => ?_)
  · exact integral_nonneg fun ω =>
      (scaled_trace_bound (sample ω) (Nat.succ_pos n) hD diam p).1
  · have hmono :
        ∫ ω, ((OMA.S_mo_79854.scaled (sample ω) (n + 1)) ^ (p + 1)).trace / (n + 1 : ℕ) ∂μ ≤
        ∫ _ω : Ω, D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) ∂μ :=
      integral_mono (_hint n) (integrable_const _) fun ω =>
        (scaled_trace_bound (sample ω) (Nat.succ_pos n) hD diam p).2
    simpa [measureReal_def] using hmono
