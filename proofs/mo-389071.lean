import OMAStatements.S_mo_389071

theorem OMA.solution : type_of% @OMA.S_mo_389071.main := by
  intro m a b v hv
  classical
  let S : Finset (Fin m) := Finset.univ.filter (fun i => inner ℝ (a i) v < b i)
  let δ : Fin m → ℝ := fun i => (b i - inner ℝ (a i) v) / (‖a i‖ + 1)
  let ε : ℝ := if h : S.Nonempty then S.inf' h δ else 1
  have hεpos : 0 < ε := by
    by_cases h : S.Nonempty
    · simp only [ε, dif_pos h, Finset.lt_inf'_iff]
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact div_pos (by linarith) (by linarith [norm_nonneg (a i)])
    · simp only [ε, dif_neg h]
      norm_num
  refine ⟨ε, hεpos, fun r hr0 hrε => ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Metric.mem_sphere, Set.mem_iInter]
  constructor
  · rintro ⟨hx, hdist⟩
    refine ⟨hdist, fun i hi => ?_⟩
    rw [inner_sub_right, hi]
    linarith [hx i]
  · rintro ⟨hdist, htight⟩
    refine ⟨fun i => ?_, hdist⟩
    rcases eq_or_lt_of_le (hv i) with heq | hlt
    · have h := htight i heq
      rw [inner_sub_right, heq] at h
      linarith
    · have hiS : i ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlt
      have hne : S.Nonempty := ⟨i, hiS⟩
      have hεle : ε ≤ δ i := by
        simp only [ε, dif_pos hne]
        exact Finset.inf'_le δ hiS
      have hxv : ‖x - v‖ = r := by simpa [dist_eq_norm] using hdist
      have hcs : inner ℝ (a i) (x - v) ≤ ‖a i‖ * ‖x - v‖ := real_inner_le_norm (a i) (x - v)
      have hden : 0 < ‖a i‖ + 1 := by linarith [norm_nonneg (a i)]
      have hmul : (‖a i‖ + 1) * r < b i - inner ℝ (a i) v := by
        have hlt' : r < (b i - inner ℝ (a i) v) / (‖a i‖ + 1) := lt_of_lt_of_le hrε hεle
        have := (lt_div_iff₀ hden).mp hlt'
        linarith
      have hinner : inner ℝ (a i) x = inner ℝ (a i) v + inner ℝ (a i) (x - v) := by
        rw [inner_sub_right]
        ring
      nlinarith [norm_nonneg (a i)]
