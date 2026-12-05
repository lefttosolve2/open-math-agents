import OMAStatements.S_mo_235223

/-!
# Proof for MathOverflow 235223

Points in `(Metric.ball 0 (1 / 2)) ^ n` all have norm `< 1 / 2 < 1` and pairwise distances
`< 1 / 2 + 1 / 2 = 1`, giving the first volume lower bound via `Measure.pi_pi`. Scaling the
open unit ball of `EuclideanSpace ℝ (Fin d)` by `1 / 2` yields the factor `(1 / 2) ^ (n * d)`.
-/

open MeasureTheory
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_235223.main := by
  intro n d
  let Bhalf : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (1 / 2)
  let Bone : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  have hsub : Set.pi Set.univ (fun _ : Fin n => Bhalf) ⊆ OMA.S_mo_235223.config n d := by
    intro x hx
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Bhalf, Metric.mem_ball,
      dist_zero_right] at hx
    refine ⟨fun i => lt_trans (hx i) (by norm_num), fun i j => ?_⟩
    calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le (x i) (x j)
      _ < 1 / 2 + 1 / 2 := add_lt_add (hx i) (hx j)
      _ = 1 := by norm_num
  have hpi : volume (Set.pi Set.univ (fun _ : Fin n => Bhalf)) = volume Bhalf ^ n := by
    change Measure.pi (fun _ : Fin n => volume) (Set.pi Set.univ (fun _ : Fin n => Bhalf)) = _
    rw [Measure.pi_pi]
    simp
  have h1 : volume Bhalf ^ n ≤ volume (OMA.S_mo_235223.config n d) := by
    rw [← hpi]
    exact measure_mono hsub
  have hscale_set : (1 / 2 : ℝ) • Bone = Bhalf := by
    ext x
    rw [Set.mem_smul_set]
    simp only [Bone, Bhalf, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    · intro hx
      refine ⟨(2 : ℝ) • x, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      · rw [smul_smul]
        norm_num
  have hscale_vol : volume Bhalf = (1 / 2 : ENNReal) ^ d * volume Bone := by
    rw [← hscale_set, Measure.addHaar_smul volume (1 / 2 : ℝ) Bone]
    have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    rw [hrank, abs_of_nonneg (by norm_num)]
    congr 1
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have h2 : (1 / 2 : ENNReal) ^ (n * d) * volume Bone ^ n ≤
      volume (OMA.S_mo_235223.config n d) := by
    refine le_trans ?_ h1
    rw [hscale_vol, mul_pow, ← pow_mul, mul_comm d n]
  exact ⟨h1, h2⟩
