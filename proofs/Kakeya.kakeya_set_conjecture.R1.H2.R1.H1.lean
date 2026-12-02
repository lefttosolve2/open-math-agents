import OMAReductions.R_Kakeya_kakeya_set_conjecture_R1_H2_R1

namespace KakeyaBridgeProof

private lemma tsum_even_add_odd_ennreal (f : ℕ → ENNReal) :
    (∑' k : ℕ, f k) = (∑' j : ℕ, f (2 * j)) + (∑' j : ℕ, f (2 * j + 1)) :=
  (tsum_even_add_odd ENNReal.summable ENNReal.summable).symm

private lemma tsum_geom_half_ennreal :
    (∑' j : ℕ, (ENNReal.ofReal ((1 : ℝ) / 2)) ^ j) = 2 := by
  rw [ENNReal.tsum_geometric]
  have hhalf : ENNReal.ofReal ((1 : ℝ) / 2) = (2 : ENNReal)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hhalf]
  have hsub : (1 : ENNReal) - (2 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ := by
    rw [ENNReal.sub_eq_of_eq_add (by simp)]
    rw [← two_mul]
    exact (ENNReal.mul_inv_cancel (by norm_num) (by simp)).symm
  rw [hsub, inv_inv]

end KakeyaBridgeProof

theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1.H1 := by
  intro h2 n hn F hF s hs0 hsn
  obtain ⟨ε, hε, hcov⟩ := h2 hn F hF s hs0 hsn
  refine ⟨ENNReal.ofReal (ε / 2), ENNReal.ofReal_pos.mpr (by linarith), ?_⟩
  intro x r Z hZ hFsub hr
  have hz_ex : ∃ z : ℕ → EuclideanSpace ℝ (Fin n), Z ⊆ Set.range z := by
    by_cases hne : Z.Nonempty
    · obtain ⟨z, hz⟩ := hZ.exists_eq_range hne
      exact ⟨z, hz.subset⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨fun _ => 0, ?_⟩
      simp [hne]
  obtain ⟨z, hz⟩ := hz_ex
  let t : ℝ := min ((1 : ℝ) / 2) (ε / 8)
  have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
  have ht_le_half : t ≤ (1 : ℝ) / 2 := min_le_left _ _
  have ht_le_eps : t ≤ ε / 8 := min_le_right _ _
  let w : ℕ → ℝ := fun j => t * ((1 : ℝ) / 2) ^ j
  have hw_pos : ∀ j, 0 < w j := fun j => by positivity
  have hw_le_one : ∀ j, w j ≤ 1 := fun j => by
    have hpow : ((1 : ℝ) / 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  let δ : ℕ → ℝ := fun j => (w j) ^ ((1 : ℝ) / s)
  have hδ_pos : ∀ j, 0 < δ j := fun j => Real.rpow_pos_of_pos (hw_pos j) _
  have hδ_le_one : ∀ j, δ j ≤ 1 := fun j =>
    Real.rpow_le_one (le_of_lt (hw_pos j)) (hw_le_one j) (by positivity)
  have hδ_pow : ∀ j, ENNReal.ofReal (δ j) ^ s = ENNReal.ofReal (w j) := fun j => by
    rw [ENNReal.ofReal_rpow_of_pos (hδ_pos j)]
    congr 1
    dsimp [δ]
    rw [← Real.rpow_mul (le_of_lt (hw_pos j))]
    rw [one_div_mul_cancel (ne_of_gt hs0), Real.rpow_one]
  have hδ_sum : (∑' j : ℕ, ENNReal.ofReal (δ j) ^ s) ≤ ENNReal.ofReal (ε / 4) := by
    have hrew : (∑' j : ℕ, ENNReal.ofReal (δ j) ^ s) =
        ∑' j : ℕ, ENNReal.ofReal t * (ENNReal.ofReal ((1 : ℝ) / 2)) ^ j := by
      refine tsum_congr (fun j => ?_)
      rw [hδ_pow j]
      dsimp [w]
      rw [ENNReal.ofReal_mul (le_of_lt ht_pos)]
      rw [ENNReal.ofReal_pow (by norm_num)]
    rw [hrew, ENNReal.tsum_mul_left, KakeyaBridgeProof.tsum_geom_half_ennreal]
    have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_mul (le_of_lt ht_pos)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let x' : ℕ → EuclideanSpace ℝ (Fin n) := fun k =>
    if k % 2 = 0 then x (k / 2) else z (k / 2)
  let r' : ℕ → ℝ := fun k =>
    if k % 2 = 0 then (if 0 < r (k / 2) then r (k / 2) else δ (k / 2)) else δ (k / 2)
  have hr'_pos_le : ∀ k, 0 < r' k ∧ r' k ≤ 1 := by
    intro k
    dsimp [r']
    split_ifs with h1 h2
    · exact ⟨h2, (hr (k / 2)).2⟩
    · exact ⟨hδ_pos (k / 2), hδ_le_one (k / 2)⟩
    · exact ⟨hδ_pos (k / 2), hδ_le_one (k / 2)⟩
  have hF_cov' : F ⊆ ⋃ k, Metric.ball (x' k) (r' k) := by
    intro y hy
    rcases hFsub hy with hyZ | hyB
    · obtain ⟨j, rfl⟩ := hz hyZ
      refine Set.mem_iUnion.mpr ⟨2 * j + 1, ?_⟩
      have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * j + 1) / 2 = j := by omega
      simp only [x', r', hmod, ↓reduceIte, hdiv]
      exact Metric.mem_ball_self (hδ_pos j)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyB
      refine Set.mem_iUnion.mpr ⟨2 * j, ?_⟩
      have hmod : (2 * j) % 2 = 0 := by omega
      have hdiv : (2 * j) / 2 = j := by omega
      simp only [x', r', hmod, ↓reduceIte, hdiv]
      have hrj_pos : 0 < r j := by
        by_contra hle
        have hzero : r j = 0 := le_antisymm (not_lt.mp hle) (hr j).1
        rw [hzero, Metric.ball_zero] at hj
        exact hj
      simp only [hrj_pos, ↓reduceIte]
      exact hj
  have hlower := hcov x' r' hF_cov' hr'_pos_le
  have heven_le : ∀ j, ENNReal.ofReal (r' (2 * j)) ^ s ≤
      ENNReal.ofReal (r j) ^ s + ENNReal.ofReal (δ j) ^ s := by
    intro j
    have hmod : (2 * j) % 2 = 0 := by omega
    have hdiv : (2 * j) / 2 = j := by omega
    simp only [r', hmod, ↓reduceIte, hdiv]
    split_ifs
    · exact le_self_add
    · exact le_add_self
  have hodd_eq : ∀ j, ENNReal.ofReal (r' (2 * j + 1)) ^ s = ENNReal.ofReal (δ j) ^ s := by
    intro j
    have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * j + 1) / 2 = j := by omega
    simp only [r', hmod, ↓reduceIte, hdiv]
  have hupper : (∑' k : ℕ, ENNReal.ofReal (r' k) ^ s) ≤
      (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 2) := by
    rw [KakeyaBridgeProof.tsum_even_add_odd_ennreal]
    have h1 : (∑' j : ℕ, ENNReal.ofReal (r' (2 * j)) ^ s) ≤
        (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + (∑' j : ℕ, ENNReal.ofReal (δ j) ^ s) := by
      calc (∑' j : ℕ, ENNReal.ofReal (r' (2 * j)) ^ s)
          ≤ ∑' j : ℕ, (ENNReal.ofReal (r j) ^ s + ENNReal.ofReal (δ j) ^ s) :=
            ENNReal.tsum_le_tsum heven_le
        _ = (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + (∑' j : ℕ, ENNReal.ofReal (δ j) ^ s) :=
            ENNReal.tsum_add
    have h2 : (∑' j : ℕ, ENNReal.ofReal (r' (2 * j + 1)) ^ s) =
        ∑' j : ℕ, ENNReal.ofReal (δ j) ^ s := tsum_congr hodd_eq
    have hadd_eps : ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) = ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    calc (∑' j : ℕ, ENNReal.ofReal (r' (2 * j)) ^ s) +
          (∑' j : ℕ, ENNReal.ofReal (r' (2 * j + 1)) ^ s)
        ≤ ((∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + (∑' j : ℕ, ENNReal.ofReal (δ j) ^ s)) +
          (∑' j : ℕ, ENNReal.ofReal (δ j) ^ s) := by rw [h2]; exact add_le_add h1 le_rfl
      _ = (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) +
          ((∑' j : ℕ, ENNReal.ofReal (δ j) ^ s) + (∑' j : ℕ, ENNReal.ofReal (δ j) ^ s)) :=
          add_assoc _ _ _
      _ ≤ (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) +
          (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) :=
          add_le_add le_rfl (add_le_add hδ_sum hδ_sum)
      _ = (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 2) := by rw [hadd_eps]
  have hcomb : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) ≤
      (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 2) := by
    have heps : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    rw [← heps]
    exact hlower.trans hupper
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcomb
