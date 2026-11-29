import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1

-- Credit: @Oceanswave
open scoped Classical

private lemma dyadic_bucket {α : Type*} (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ (U : Finset α) (deg : α → ℕ), N ≤ U.card →
        (∀ u ∈ U, 3 * deg u ≤ U.card - 1) →
        (∀ u ∈ U, η * (U.card : ℝ) ≤ (deg u : ℝ)) →
        ∃ W : Finset α, ∃ D : ℕ,
          W ⊆ U ∧ c * (U.card : ℝ) ≤ (W.card : ℝ) ∧
          c * (U.card : ℝ) ≤ (D : ℝ) ∧ 3 * D ≤ U.card ∧
          c * (U.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) ∧
          ∀ u ∈ W, D ≤ deg u ∧ deg u < 2 * D := by
  let K : ℕ := ⌈1 / η⌉₊ + 2
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  refine ⟨η / (2 * (K : ℝ)), by positivity, ⌈2 / η⌉₊ + 2, fun U deg hN hstar hmin => ?_⟩
  have hUpos : 0 < U.card := by omega
  have hUposR : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUpos
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hUpos
  have hηlt1 : η < 1 := by
    have h1 := hmin u0 hu0
    have h2 : (3 : ℝ) * (deg u0 : ℝ) ≤ (U.card : ℝ) := by
      have := hstar u0 hu0; exact_mod_cast (show 3 * deg u0 ≤ U.card by omega)
    nlinarith
  have hηU : 2 ≤ η * (U.card : ℝ) := by
    have h1 : 2 / η ≤ (U.card : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 / η⌉₊ ≤ U.card by omega))
    have := mul_le_mul_of_nonneg_left h1 hη.le
    have heq : η * (2 / η) = 2 := by field_simp [hη.ne']
    linarith
  let D0 : ℕ := ⌊η * (U.card : ℝ)⌋₊
  have hD0_ge : (η / 2) * (U.card : ℝ) ≤ (D0 : ℝ) := by
    have := Nat.sub_one_lt_floor (η * (U.card : ℝ))
    linarith
  have hD0_le : ∀ u ∈ U, D0 ≤ deg u := fun u hu => by
    have h1 : (D0 : ℝ) ≤ (deg u : ℝ) := (Nat.floor_le (by positivity)).trans (hmin u hu)
    exact_mod_cast h1
  have hpowK : (U.card : ℝ) ≤ ((2 ^ K * D0 : ℕ) : ℝ) := by
    have h2m : ⌈1 / η⌉₊ + 1 ≤ 2 ^ (⌈1 / η⌉₊ + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    have h2K : 2 * (⌈1 / η⌉₊ + 1) ≤ 2 ^ K := by
      change 2 * (⌈1 / η⌉₊ + 1) ≤ 2 ^ (⌈1 / η⌉₊ + 1 + 1)
      rw [pow_succ]; omega
    have h2KR : 2 / η ≤ (2 ^ K : ℝ) := by
      have hceil : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
      have hcast : (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) ≤ (2 ^ K : ℝ) := by exact_mod_cast h2K
      have h2div : 2 / η = 2 * (1 / η) := by ring
      linarith
    have hprod : (2 / η) * ((η / 2) * (U.card : ℝ)) ≤ (2 ^ K : ℝ) * (D0 : ℝ) :=
      mul_le_mul h2KR hD0_ge (by positivity) (by positivity)
    have hsimp : (2 / η) * ((η / 2) * (U.card : ℝ)) = (U.card : ℝ) := by field_simp [hη.ne']
    push_cast
    linarith
  have hltK : ∀ u ∈ U, deg u < 2 ^ K * D0 := fun u hu => by
    have h1 : deg u < U.card := by have := hstar u hu; omega
    have h2 : U.card ≤ 2 ^ K * D0 := by exact_mod_cast hpowK
    omega
  let B : ℕ → Finset α := fun j => U.filter (fun u => 2 ^ j * D0 ≤ deg u ∧ deg u < 2 ^ (j + 1) * D0)
  have hcov : U ⊆ (Finset.range K).biUnion B := by
    intro u hu
    let J := (Finset.range K).filter (fun j => 2 ^ j * D0 ≤ deg u)
    have hJne : J.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      simpa using hD0_le u hu⟩⟩
    let j := J.max' hJne
    have hjmem : j ∈ J := Finset.max'_mem J hJne
    obtain ⟨hjK, hjle⟩ := Finset.mem_filter.mp hjmem
    have hjltK : j < K := Finset.mem_range.mp hjK
    have hjub : deg u < 2 ^ (j + 1) * D0 := by
      by_cases hlast : j + 1 = K
      · rw [hlast]; exact hltK u hu
      · by_contra hge
        push Not at hge
        have hmem1 : j + 1 ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
        have := Finset.le_max' J (j + 1) hmem1
        omega
    exact Finset.mem_biUnion.mpr ⟨j, hjK, Finset.mem_filter.mpr ⟨hu, hjle, hjub⟩⟩
  have hsum_ge : U.card ≤ ∑ j ∈ Finset.range K, (B j).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hex_j : ∃ j ∈ Finset.range K, (U.card : ℝ) ≤ (K : ℝ) * ((B j).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ j ∈ Finset.range K, (K : ℝ) * ((B j).card : ℝ) <
        ∑ _j ∈ Finset.range K, (U.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    have hsumR : (U.card : ℝ) ≤ ∑ j ∈ Finset.range K, ((B j).card : ℝ) := by exact_mod_cast hsum_ge
    nlinarith
  obtain ⟨j, _, hjcard⟩ := hex_j
  let W := B j
  let D := 2 ^ j * D0
  have hWge1 : (U.card : ℝ) / (K : ℝ) ≤ (W.card : ℝ) := by
    rw [div_le_iff₀ hKpos]; linarith
  have hDge1 : (η / 2) * (U.card : ℝ) ≤ (D : ℝ) := by
    have h1 : (D0 : ℝ) ≤ (D : ℝ) := by
      have : D0 ≤ 2 ^ j * D0 := Nat.le_mul_of_pos_left D0 (by positivity)
      exact_mod_cast this
    linarith
  have hWne : W.Nonempty := by
    have hpos : (0 : ℝ) < (W.card : ℝ) := lt_of_lt_of_le (div_pos hUposR hKpos) hWge1
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨u1, hu1⟩ := hWne
  have h3D : 3 * D ≤ U.card := by
    have h1 := (Finset.mem_filter.mp hu1).2.1
    have h2 := hstar u1 (Finset.mem_filter.mp hu1).1
    omega
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  refine ⟨W, D, Finset.filter_subset _ U, ?_, ?_, h3D, ?_, ?_⟩
  · have hstep : η / (2 * (K : ℝ)) * (U.card : ℝ) = (η / 2) * ((U.card : ℝ) / (K : ℝ)) := by ring
    rw [hstep]
    nlinarith [div_pos hUposR hKpos]
  · have hstep : η / (2 * (K : ℝ)) * (U.card : ℝ) ≤ (η / 2) * (U.card : ℝ) := by
      have : (η / 2) / (K : ℝ) ≤ η / 2 := div_le_self (by positivity) hK1
      have heq : η / (2 * (K : ℝ)) = (η / 2) / (K : ℝ) := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right this hUposR.le
    linarith
  · have hmul := mul_le_mul hWge1 hDge1 (by positivity) (by positivity)
    have hsimp : (U.card : ℝ) / (K : ℝ) * (η / 2 * (U.card : ℝ)) =
        η / (2 * (K : ℝ)) * (U.card : ℝ) ^ 2 := by ring
    linarith
  · intro u hu
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hu
    have h2D : 2 ^ (j + 1) * D0 = 2 * D := by dsimp [D]; rw [pow_succ]; ring
    exact ⟨hlo, h2D ▸ hhi⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1.H2 := by
  intro η hη
  obtain ⟨c, hc, N, h⟩ := dyadic_bucket (α := ℂ) η hη
  exact ⟨c, hc, N, fun Z Q hN hstar hmin =>
    h Z (fun z => (Q.filter (fun F => z ∈ F)).card) hN hstar hmin⟩
