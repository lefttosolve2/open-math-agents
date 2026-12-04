import OMAStatements.S_mo_361515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_361515.main := by
  intro 𝕜 _ V _ _ _ φ
  have T (i f) : (⨆ j, ENNReal.ofReal ‖φ i j f‖) = ⊤ ↔ ∀ n : ℕ, ∃ j, (n : ℝ) < ‖φ i j f‖ := by
    simp only [iSup_eq_top, ← ENNReal.natCast_lt_ofReal]
    exact ⟨fun h n => h n (ENNReal.natCast_lt_top n), fun h b hb =>
      let ⟨n, hn⟩ := ENNReal.exists_nat_gt hb.ne; (h n).imp fun j => hn.trans⟩
  simp only [T]
  refine ⟨fun h => ?_, fun ⟨f, hf⟩ i => ⟨f, hf i⟩⟩
  have D (i n : ℕ) : Dense (⋃ j, {x : V | (n : ℝ) < ‖φ i j x‖}) := by
    obtain ⟨v, hv⟩ := h i
    refine Metric.dense_iff.2 fun x ε hε => ?_
    have ht : 0 < ε / (‖v‖ + 1) := by positivity
    set t := ε / (‖v‖ + 1)
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * n / t)
    obtain ⟨j, hj⟩ := hv m
    by_cases hx : (n : ℝ) < ‖φ i j x‖
    · exact ⟨x, Metric.mem_ball_self hε, Set.mem_iUnion.2 ⟨j, hx⟩⟩
    refine ⟨x + (t : 𝕜) • v, ?_, Set.mem_iUnion.2 ⟨j, ?_⟩⟩
    · simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, RCLike.norm_ofReal, abs_of_pos ht]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    · have := norm_sub_le (φ i j (x + (t : 𝕜) • v)) (φ i j x)
      simp only [map_add, map_smul, add_sub_cancel_left, norm_smul, RCLike.norm_ofReal, abs_of_pos ht] at this
      have := (div_lt_iff₀ ht).1 hm
      have := mul_lt_mul_of_pos_left hj ht
      simp only [Set.mem_setOf_eq, map_add, map_smul]
      nlinarith
  obtain ⟨f, hf⟩ := (dense_iInter_of_isOpen (f := fun p : ℕ × ℕ => ⋃ j, {x : V | (p.2 : ℝ) < ‖φ p.1 j x‖})
    (fun p => isOpen_iUnion fun j => isOpen_lt continuous_const (φ p.1 j).continuous.norm) fun p => D _ _).nonempty
  exact ⟨f, fun i n => Set.mem_iUnion.1 (Set.mem_iInter.1 hf (i, n))⟩
