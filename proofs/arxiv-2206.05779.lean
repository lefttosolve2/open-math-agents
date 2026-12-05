import OMAStatements.S_arxiv_2206_05779

namespace OMA.P_arxiv_2206_05779

open OMA.S_arxiv_2206_05779 Filter Topology

private lemma error_pos (n : ℕ) : 0 < error n := by
  unfold error
  positivity

private noncomputable def stdOracle {k : ℕ} (x : Fin k → ℝ) : ℕ → Fin k → Dyad :=
  fun n i => (⌊x i * (2 : ℝ) ^ (n + 1)⌋, n + 1)

private lemma stdOracle_isOracle {k : ℕ} (x : Fin k → ℝ) : IsOracle x (stdOracle x) := by
  intro n
  rw [dist_pi_lt_iff (error_pos n)]
  intro i
  simp only [value, stdOracle, dyadValue, Real.dist_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have hfl1 : (⌊x i * (2 : ℝ) ^ (n + 1)⌋ : ℝ) ≤ x i * (2 : ℝ) ^ (n + 1) := Int.floor_le _
  have hfl2 : x i * (2 : ℝ) ^ (n + 1) - 1 < (⌊x i * (2 : ℝ) ^ (n + 1)⌋ : ℝ) := by
    linarith [Int.lt_floor_add_one (x i * (2 : ℝ) ^ (n + 1))]
  have hdiff : |(⌊x i * (2 : ℝ) ^ (n + 1)⌋ : ℝ) / (2 : ℝ) ^ (n + 1) - x i| <
      1 / (2 : ℝ) ^ (n + 1) := by
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ h2pos]
      have h1 : (-(1 / (2 : ℝ) ^ (n + 1)) + x i) * (2 : ℝ) ^ (n + 1) =
          x i * (2 : ℝ) ^ (n + 1) - 1 := by
        field_simp [h2pos.ne']
        ring
      linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ h2pos]
      have h1 : (1 / (2 : ℝ) ^ (n + 1) + x i) * (2 : ℝ) ^ (n + 1) =
          x i * (2 : ℝ) ^ (n + 1) + 1 := by
        field_simp [h2pos.ne']
        ring
      linarith
  have herr : (1 : ℝ) / (2 : ℝ) ^ (n + 1) < error n := by
    unfold error
    rw [one_div, one_div, inv_pow]
    have hlt : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]
      have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      linarith
    exact inv_strictAnti₀ (by positivity) hlt
  exact lt_trans hdiff herr

theorem solution : type_of% @OMA.S_arxiv_2206_05779.main := by
  intro k S f run hfinite hcorrect
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  have htend : Tendsto error atTop (𝓝 0) := by
    unfold error
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hev : ∀ᶠ n in atTop, error n < ε / 2 :=
    htend.eventually (gt_mem_nhds (by linarith))
  obtain ⟨n, hn⟩ := hev.exists
  let ox := stdOracle x.val
  have hox : IsOracle x.val ox := stdOracle_isOracle x.val
  obtain ⟨q, hrun_q, hdist_x⟩ := hcorrect x ox hox n
  obtain ⟨N, hN⟩ := hfinite n ox q hrun_q
  have hdelta : ∃ δ : ℝ, 0 < δ ∧ ∀ j < N, dist (value (ox j)) x.val + δ ≤ error j := by
    by_cases hN0 : N = 0
    · refine ⟨1, zero_lt_one, fun j hj => by omega⟩
    · have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr hN0
      obtain ⟨j₀, hj₀, hmin⟩ :=
        Finset.exists_min_image (Finset.range N) (fun j => error j - dist (value (ox j)) x.val) hne
      let δ := error j₀ - dist (value (ox j₀)) x.val
      have hδ_pos : 0 < δ := sub_pos.mpr (hox j₀)
      refine ⟨δ, hδ_pos, fun j hj => ?_⟩
      have hle := hmin j (Finset.mem_range.mpr hj)
      linarith
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hdelta
  refine ⟨δ, hδ_pos, fun y hy => ?_⟩
  let other : ℕ → Fin k → Dyad := fun j => if j < N then ox j else stdOracle y.val j
  have hother_oracle : IsOracle y.val other := by
    intro j
    dsimp only [other]
    split_ifs with hj
    · calc
        dist (value (ox j)) y.val ≤ dist (value (ox j)) x.val + dist x.val y.val :=
          dist_triangle _ _ _
        _ = dist (value (ox j)) x.val + dist y x := by rw [dist_comm x.val y.val]; rfl
        _ < dist (value (ox j)) x.val + δ := by linarith
        _ ≤ error j := hδ_le j hj
    · exact stdOracle_isOracle y.val j
  have hrun_other : run n other = some q := hN other (fun j hj => if_pos hj)
  obtain ⟨q', hrun_q', hdist_y⟩ := hcorrect y other hother_oracle n
  have hqq' : q' = q := Option.some.inj (hrun_q'.symm.trans hrun_other)
  rw [hqq'] at hdist_y
  calc
    dist (f y) (f x) ≤ dist (f y) (value q) + dist (value q) (f x) := dist_triangle _ _ _
    _ = dist (value q) (f y) + dist (value q) (f x) := by rw [dist_comm (f y) (value q)]
    _ < error n + error n := add_lt_add hdist_y hdist_x
    _ < ε := by linarith

end OMA.P_arxiv_2206_05779

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05779.main :=
  OMA.P_arxiv_2206_05779.solution
