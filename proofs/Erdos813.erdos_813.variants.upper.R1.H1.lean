import OMAReductions.R_Erdos813_erdos_813_variants_upper_R1

/-!
Derives `∃ c₂ > 0, h(n) = O(n^(1/2 - c₂))` with `c₂ = 1 / q` from `(k + 1)`-clique-free graphs
`G : SimpleGraph (Fin n)` satisfying `EverySevenHasTriangle G` and `k ^ (2 * q) ≤ C * n ^ (q - 2)`,
bounding `G.cliqueNum ≤ k` and extracting `(2 * q)`-th roots via `Real.rpow_le_rpow`.
-/

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_upper_R1.H1 := by
  rintro ⟨q, hq3, C, hCpos, hC⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  refine ⟨1 / (q : ℝ), by positivity, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ) ^ (1 / (2 * (q : ℝ))), Filter.eventually_atTop.mpr ⟨7, fun n hn => ?_⟩⟩
  obtain ⟨G, hESH, k, hk_pow, hk_free⟩ := hC n hn
  have hclique_le : G.cliqueNum ≤ k := by
    by_contra hlt
    push Not at hlt
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ s.card by
      rw [hs.card_eq]; omega)
    have ht_clique : G.IsNClique (k + 1) t :=
      ⟨hs.isClique.subset (by exact_mod_cast hts), htcard⟩
    exact hk_free t ht_clique
  have hh_le_k : Erdos813.h n ≤ k := by
    unfold Erdos813.h
    have hmem : G.cliqueNum ∈ {k : ℕ | ∃ G : SimpleGraph (Fin n), Erdos813.EverySevenHasTriangle G ∧ G.cliqueNum = k} :=
      ⟨G, hESH, rfl⟩
    exact (Nat.sInf_le hmem).trans hclique_le
  have hh_pow : (Erdos813.h n : ℝ) ^ (2 * q) ≤ (C : ℝ) * (n : ℝ) ^ (q - 2) := by
    have hnat : Erdos813.h n ^ (2 * q) ≤ C * n ^ (q - 2) :=
      (Nat.pow_le_pow_left hh_le_k (2 * q)).trans hk_pow
    exact_mod_cast hnat
  have hexp_pos : (0 : ℝ) ≤ 1 / (2 * (q : ℝ)) := by positivity
  have hrpow := Real.rpow_le_rpow (by positivity) hh_pow hexp_pos
  have hlhs : ((Erdos813.h n : ℝ) ^ (2 * q)) ^ (1 / (2 * (q : ℝ))) = (Erdos813.h n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hmul : ((2 * q : ℕ) : ℝ) * (1 / (2 * (q : ℝ))) = 1 := by
      push_cast
      field_simp
    rw [hmul, Real.rpow_one]
  have hrhs : ((C : ℝ) * (n : ℝ) ^ (q - 2)) ^ (1 / (2 * (q : ℝ))) =
      (C : ℝ) ^ (1 / (2 * (q : ℝ))) * (n : ℝ) ^ (1 / 2 - 1 / (q : ℝ)) := by
    rw [Real.mul_rpow (Nat.cast_nonneg C) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 2
    rw [Nat.cast_sub (by omega : 2 ≤ q)]
    push_cast
    field_simp
  rw [hlhs, hrhs] at hrpow
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact hrpow
