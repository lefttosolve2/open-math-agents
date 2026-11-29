import OMAStatements.S_mo_250714

namespace OMA.P_mo_250714

open MeasureTheory

theorem cube_closed (n : ℕ) (c : ℤ × (Fin n → ℤ)) :
    IsClosed {x : Fin n → ℝ | ∀ i, (c.2 i : ℝ) / 2 ^ c.1 ≤ x i ∧
      x i ≤ ((c.2 i : ℝ) + 1) / 2 ^ c.1} := by
  simp only [Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun i =>
    (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)

theorem dense_e : DenseRange (fun j : ℕ => fun _ : Fin 1 => ((Denumerable.ofNat ℚ j : ℚ) : ℝ)) := by
  have h1 : DenseRange (fun r : ℝ => fun _ : Fin 1 => r) := by
    apply Function.Surjective.denseRange
    intro x
    exact ⟨x 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  have h2 : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  have h3 : DenseRange (fun j : ℕ => (Denumerable.ofNat ℚ j : ℚ)) :=
    Function.Surjective.denseRange (Denumerable.eqv ℚ).symm.surjective
  exact (h1.comp h2 (continuous_pi fun _ => continuous_id)).comp h3
    ((continuous_pi fun _ => continuous_id).comp Rat.continuous_coe_real)

end OMA.P_mo_250714

open MeasureTheory OMA.P_mo_250714 in
theorem OMA.solution : type_of% @OMA.S_mo_250714.main := by
  intro H
  set e : ℕ → (Fin 1 → ℝ) := fun j _ => ((Denumerable.ofNat ℚ j : ℚ) : ℝ) with he_def
  set r : ℕ → ℝ := fun j => (1 / 16) * (1 / 2) ^ j with hr_def
  have hr : ∀ j, 0 < r j := fun j => by positivity
  set D : Set (Fin 1 → ℝ) := ⋃ j, Metric.ball (e j) (r j) with hD_def
  have hDd : Dense D := by
    refine (dense_e).mono ?_
    rintro _ ⟨j, rfl⟩
    exact Set.mem_iUnion.2 ⟨j, Metric.mem_ball_self (hr j)⟩
  set S : Set (Fin 1 → ℝ) := Metric.ball 0 1 ∩ D with hS_def
  have hSo : IsOpen S := Metric.isOpen_ball.inter (isOpen_iUnion fun j => Metric.isOpen_ball)
  have hSb : Bornology.IsBounded S := Metric.isBounded_ball.subset Set.inter_subset_left
  obtain ⟨C, hsub, hvol⟩ := H 1 S hSo hSb (1 / 4) (by norm_num)
  set U := ⋃ c ∈ C, {x : Fin 1 → ℝ | ∀ i, (c.2 i : ℝ) / 2 ^ c.1 ≤ x i ∧
        x i ≤ ((c.2 i : ℝ) + 1) / 2 ^ c.1} with hU_def
  have hUc : IsClosed U := isClosed_biUnion_finset fun c _ => cube_closed 1 c
  have hball : Metric.ball (0 : Fin 1 → ℝ) 1 ⊆ U :=
    (hDd.open_subset_closure_inter Metric.isOpen_ball).trans (closure_minimal hsub hUc)
  have h2 : ENNReal.ofReal 2 ≤ volume U := by
    have := measure_mono (μ := volume) hball
    rw [Real.volume_pi_ball _ one_pos] at this
    simpa using this
  have hsum : Summable (fun j : ℕ => (1 / 8 : ℝ) * (1 / 2) ^ j) :=
    (summable_geometric_two).mul_left _
  have hS : volume S ≤ ENNReal.ofReal (1 / 4) := by
    calc volume S ≤ volume D := measure_mono Set.inter_subset_right
      _ ≤ ∑' j, volume (Metric.ball (e j) (r j)) := measure_iUnion_le _
      _ = ∑' j, ENNReal.ofReal ((1 / 8 : ℝ) * (1 / 2) ^ j) := by
        congr 1; funext j
        rw [Real.volume_pi_ball _ (hr j)]
        congr 1; simp [hr_def]; ring
      _ = ENNReal.ofReal (∑' j, (1 / 8 : ℝ) * (1 / 2) ^ j) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum).symm
      _ = ENNReal.ofReal (1 / 4) := by
        rw [tsum_mul_left, tsum_geometric_two]; norm_num
  have : volume U < ENNReal.ofReal (1 / 2) := by
    calc volume U < volume S + ENNReal.ofReal (1 / 4) := hvol
      _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := by gcongr
      _ = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have := h2.trans_lt this
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at this
  norm_num at this
