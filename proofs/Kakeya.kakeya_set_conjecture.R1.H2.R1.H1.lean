import OMAReductions.R_Kakeya_kakeya_set_conjecture_R1_H2_R1

-- Credit: @Oceanswave
/-! Proves `Kakeya.kakeya_set_conjecture.R1.H2.R1.H1`: covers the countable set `Z` and any
zero-radius terms using geometrically decaying positive radii `ρ k = (δ * 2⁻¹ ^ k) ^ s⁻¹`
of total `s`-weight `≤ ENNReal.ofReal (ε / 4)`, interleaves the two covers via
`Equiv.natSumNatEquivNat`, applies `H2`, and cancels `ENNReal.ofReal (ε / 2)` via
`ENNReal.add_le_add_iff_right`. -/

open MeasureTheory AffineMap Metric
open scoped ENNReal

theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1.H1 := by
  intro h2 n hn F hF s hs hsn
  obtain ⟨ε, hε, hcov⟩ := h2 hn F hF s hs hsn
  refine ⟨ENNReal.ofReal (ε / 2), ENNReal.ofReal_pos.mpr (by linarith), ?_⟩
  intro x r Z hZ hsub hr
  let δ : ℝ := min (ε / 8) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_le8 : δ ≤ ε / 8 := min_le_left _ _
  let ρ : ℕ → ℝ := fun k => (δ * (2⁻¹ : ℝ) ^ k) ^ s⁻¹
  have hρ_pos : ∀ k : ℕ, 0 < ρ k := fun k =>
    Real.rpow_pos_of_pos (mul_pos hδ_pos (pow_pos (by norm_num) k)) _
  have hρ_le1 : ∀ k : ℕ, ρ k ≤ 1 := fun k => by
    have hprod_le : δ * (2⁻¹ : ℝ) ^ k ≤ 1 := by
      have hpow_le : (2⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    exact Real.rpow_le_one (mul_nonneg hδ_pos.le (pow_nonneg (by norm_num) k)) hprod_le
      (inv_nonneg.mpr hs.le)
  have hρ_rpow : ∀ k : ℕ, (ρ k) ^ s = δ * (2⁻¹ : ℝ) ^ k := fun k => by
    dsimp [ρ]
    rw [← Real.rpow_mul (mul_nonneg hδ_pos.le (pow_nonneg (by norm_num) k)),
      inv_mul_cancel₀ hs.ne', Real.rpow_one]
  have hρ_sum : (∑' k : ℕ, ENNReal.ofReal (ρ k) ^ s) ≤ ENNReal.ofReal (ε / 4) := by
    have hterm : ∀ k : ℕ, ENNReal.ofReal (ρ k) ^ s = ENNReal.ofReal δ * (2⁻¹ : ℝ≥0∞) ^ k := by
      intro k
      rw [ENNReal.ofReal_rpow_of_nonneg (hρ_pos k).le hs.le, hρ_rpow k,
        ENNReal.ofReal_mul hδ_pos.le, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    have heq : (∑' k : ℕ, ENNReal.ofReal (ρ k) ^ s) = ENNReal.ofReal δ * 2 := by
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    rw [heq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hδ_pos.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hz_ex : ∃ z : ℕ → EuclideanSpace ℝ (Fin n), Z ⊆ Set.range z := by
    by_cases hZne : Z.Nonempty
    · obtain ⟨z, hz⟩ := hZ.exists_eq_range hZne
      exact ⟨z, by rw [hz]⟩
    · refine ⟨fun _ => 0, fun p hp => False.elim (hZne ⟨p, hp⟩)⟩
  obtain ⟨z, hz_sub⟩ := hz_ex
  let r' : ℕ → ℝ := fun j => if 0 < r j then r j else ρ j
  have hr'_pos : ∀ j : ℕ, 0 < r' j ∧ r' j ≤ 1 := by
    intro j
    by_cases hpos : 0 < r j
    · simp only [r', if_pos hpos]
      exact ⟨hpos, (hr j).2⟩
    · simp only [r', if_neg hpos]
      exact ⟨hρ_pos j, hρ_le1 j⟩
  have hr'_sum : (∑' j : ℕ, ENNReal.ofReal (r' j) ^ s) ≤
      (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 4) := by
    have hpt : ∀ j : ℕ, ENNReal.ofReal (r' j) ^ s ≤
        ENNReal.ofReal (r j) ^ s + ENNReal.ofReal (ρ j) ^ s := by
      intro j
      by_cases hpos : 0 < r j
      · simp only [r', if_pos hpos]
        exact le_self_add
      · simp only [r', if_neg hpos]
        exact le_add_self
    calc (∑' j : ℕ, ENNReal.ofReal (r' j) ^ s)
        ≤ ∑' j : ℕ, (ENNReal.ofReal (r j) ^ s + ENNReal.ofReal (ρ j) ^ s) :=
            ENNReal.tsum_le_tsum hpt
      _ = (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + ∑' j : ℕ, ENNReal.ofReal (ρ j) ^ s :=
            ENNReal.tsum_add
      _ ≤ (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 4) :=
            add_le_add le_rfl hρ_sum
  let e : ℕ ⊕ ℕ ≃ ℕ := Equiv.natSumNatEquivNat
  let X : ℕ → EuclideanSpace ℝ (Fin n) := fun m => Sum.elim x z (e.symm m)
  let R : ℕ → ℝ := fun m => Sum.elim r' ρ (e.symm m)
  have hR_pos : ∀ m : ℕ, 0 < R m ∧ R m ≤ 1 := by
    intro m
    dsimp [R]
    rcases e.symm m with j | k
    · exact hr'_pos j
    · exact ⟨hρ_pos k, hρ_le1 k⟩
  have hFcov : F ⊆ ⋃ m, Metric.ball (X m) (R m) := by
    intro p hp
    rcases hsub hp with hpZ | hpU
    · obtain ⟨k, hk⟩ := hz_sub hpZ
      refine Set.mem_iUnion.mpr ⟨e (.inr k), ?_⟩
      simp only [X, R, Equiv.symm_apply_apply, Sum.elim_inr, Metric.mem_ball, hk, dist_self]
      exact hρ_pos k
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpU
      have hjpos : 0 < r j := by
        by_contra hle
        have hball : Metric.ball (x j) (r j) = ∅ := Metric.ball_eq_empty.mpr (not_lt.mp hle)
        rw [hball] at hj
        exact hj
      refine Set.mem_iUnion.mpr ⟨e (.inl j), ?_⟩
      simp only [X, R, Equiv.symm_apply_apply, Sum.elim_inl, r', if_pos hjpos]
      exact hj
  have hlb : ENNReal.ofReal ε ≤ ∑' m : ℕ, ENNReal.ofReal (R m) ^ s :=
    hcov X R hFcov hR_pos
  have hsplit : (∑' m : ℕ, ENNReal.ofReal (R m) ^ s) =
      (∑' j : ℕ, ENNReal.ofReal (r' j) ^ s) + ∑' k : ℕ, ENNReal.ofReal (ρ k) ^ s := by
    have h1 : (∑' m : ℕ, ENNReal.ofReal (R m) ^ s) =
        ∑' u : ℕ ⊕ ℕ, ENNReal.ofReal (Sum.elim r' ρ u) ^ s := by
      rw [← e.tsum_eq (fun m => ENNReal.ofReal (R m) ^ s)]
      refine tsum_congr fun u => ?_
      simp only [R, Equiv.symm_apply_apply]
    rw [h1]
    exact Summable.tsum_sum ENNReal.summable ENNReal.summable
  have htot : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) ≤
      (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 2) := by
    have hhalf : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      linarith
    have hqtr : ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) = ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      linarith
    rw [hhalf]
    calc ENNReal.ofReal ε
        ≤ (∑' j : ℕ, ENNReal.ofReal (r' j) ^ s) + ∑' k : ℕ, ENNReal.ofReal (ρ k) ^ s := by
            rwa [← hsplit]
      _ ≤ ((∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 4)) +
            ENNReal.ofReal (ε / 4) := add_le_add hr'_sum hρ_sum
      _ = (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) +
            (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) := add_assoc _ _ _
      _ = (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 2) := by rw [hqtr]
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp htot
