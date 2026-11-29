import OMAReductions.R_Erdos940_erdos_940_variants_three_cubes_R1

/-!
# Proof of `OMA.R_Erdos940_erdos_940_variants_three_cubes_R1.H1`

Shows that any sum of at most three cubes (`S.card ≤ 3`) equals `a^3 + b^3 + c^3`
with `a ≤ b ≤ c`, identifies the `Set.ncard` in `Set.partialDensity` with the
filtered `Finset.range` count, and derives `Set.HasDensity 0`.
-/

open scoped Classical

private lemma sort_three_cubes (x y z : ℕ) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a ^ 3 + b ^ 3 + c ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact ⟨x, y, z, hxy, hyz, rfl⟩
    · rcases le_total x z with hxz | hzx
      · exact ⟨x, z, y, hxz, hzy, by ring⟩
      · exact ⟨z, x, y, hzx, hxy, by ring⟩
  · rcases le_total x z with hxz | hzx
    · exact ⟨y, x, z, hyx, hxz, by ring⟩
    · rcases le_total y z with hyz | hzy
      · exact ⟨y, z, x, hyz, hzx, by ring⟩
      · exact ⟨z, y, x, hzy, hyx, by ring⟩

private lemma multiset_three_cubes_to_triple {n : ℕ}
    (h : ∃ S : Multiset ℕ, S.card ≤ 3 ∧ n = (Multiset.map (· ^ 3) S).sum) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a ^ 3 + b ^ 3 + c ^ 3 = n := by
  obtain ⟨S, hcard, rfl⟩ := h
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [Multiset.card_eq_zero.mp h0]
    exact ⟨0, 0, 0, le_rfl, le_rfl, by norm_num⟩
  · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp h1
    exact ⟨0, 0, x, le_rfl, Nat.zero_le x, by simp⟩
  · obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp h2
    obtain ⟨a, b, c, hab, hbc, heq⟩ := sort_three_cubes 0 x y
    refine ⟨a, b, c, hab, hbc, ?_⟩
    simpa using heq
  · obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.mp h3
    obtain ⟨a, b, c, hab, hbc, heq⟩ := sort_three_cubes x y z
    refine ⟨a, b, c, hab, hbc, ?_⟩
    simpa [add_assoc] using heq

theorem OMA.solution : OMA.R_Erdos940_erdos_940_variants_three_cubes_R1.H1 := by
  intro hH2
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hM1 : 1 ≤ M := by
    have : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos one_pos hε) hM
    have : 0 < M := by exact_mod_cast this
    omega
  obtain ⟨N₀, hN₀⟩ := hH2 M hM1
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  have hIio : (Set.Iio N).ncard = N := by
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  rw [hIio]
  set F : Finset ℕ := (Finset.range N).filter (fun n =>
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a ^ 3 + b ^ 3 + c ^ 3 = n)
  have hsub : {n : ℕ | ∃ (S : Multiset ℕ), S.card ≤ 3 ∧ n = (Multiset.map (· ^ 3) S).sum} ∩
      Set.Iio N ⊆ (F : Set ℕ) := by
    rintro n ⟨hn, hlt⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hlt, multiset_three_cubes_to_triple hn⟩)
  have hcard_le : ({n : ℕ | ∃ (S : Multiset ℕ), S.card ≤ 3 ∧ n = (Multiset.map (· ^ 3) S).sum} ∩
      Set.Iio N).ncard ≤ F.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub F.finite_toSet
  have hnat : M * ({n : ℕ | ∃ (S : Multiset ℕ), S.card ≤ 3 ∧ n = (Multiset.map (· ^ 3) S).sum} ∩
      Set.Iio N).ncard ≤ N :=
    (Nat.mul_le_mul_left M hcard_le).trans (hN₀ N hNN₀)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hreal : (M : ℝ) * (({n : ℕ | ∃ (S : Multiset ℕ), S.card ≤ 3 ∧
      n = (Multiset.map (· ^ 3) S).sum} ∩ Set.Iio N).ncard : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hnat
  have hdiv : (({n : ℕ | ∃ (S : Multiset ℕ), S.card ≤ 3 ∧
      n = (Multiset.map (· ^ 3) S).sum} ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) ≤ 1 / (M : ℝ) := by
    rw [div_le_div_iff₀ hNpos hMpos]
    linarith
  have hlt : 1 / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hMpos]
    have := (div_lt_iff₀ hε).mp hM
    linarith
  linarith
