import OMAReductions.R_Erdos9_erdos_9_R1

-- Credit: @Oceanswave
/-! Odd-index injection, symmetric `k ≤ l` reduction, and `upperDensity > 0` bridge
(`Erdos9.erdos_9.R1.H1`). -/

open Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos9_erdos_9_R1.H1 := by
  rintro ⟨c, hc1, hunb⟩
  unfold Set.upperDensity
  have hfreq : ∃ᶠ b : ℕ in atTop,
      (1 / (2 * (c : ℝ)) : ℝ) ≤ Erdos9.Erdos9A.partialDensity Set.univ b := by
    rw [frequently_atTop]
    intro N
    obtain ⟨M, hMN, hM1, hMc⟩ := hunb N
    refine ⟨2 * M, by omega, ?_⟩
    unfold Set.partialDensity
    rw [Set.inter_univ, Set.univ_inter]
    let S_odd : Finset ℕ := (Finset.range M).filter fun m =>
      ∀ k l : ℕ, k ≤ l → 2 ^ k + 2 ^ l < 2 * m + 1 →
        ¬ (2 * m + 1 - 2 ^ k - 2 ^ l).Prime
    have hsub : (S_odd.image fun m => 2 * m + 1 : Set ℕ) ⊆ Erdos9.Erdos9A ∩ Set.Iio (2 * M) := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      rw [Finset.mem_filter, Finset.mem_range] at hm
      refine ⟨⟨⟨m, rfl⟩, ?_⟩, show 2 * m + 1 < 2 * M by omega⟩
      rintro ⟨p, k, l, hp, heq⟩
      have hkl_cases : k ≤ l ∨ l ≤ k := le_total k l
      rcases hkl_cases with hkl | hlk
      · have hlt : 2 ^ k + 2 ^ l < 2 * m + 1 := by have := hp.two_le; omega
        have hp_eq : 2 * m + 1 - 2 ^ k - 2 ^ l = p := by omega
        exact hm.2 k l hkl hlt (by rwa [hp_eq])
      · have hlt : 2 ^ l + 2 ^ k < 2 * m + 1 := by have := hp.two_le; omega
        have hp_eq : 2 * m + 1 - 2 ^ l - 2 ^ k = p := by omega
        exact hm.2 l k hlk hlt (by rwa [hp_eq])
    have hIio : Set.Iio (2 * M) = ((Finset.range (2 * M) : Finset ℕ) : Set ℕ) := by
      ext x; simp
    have hfin : (Erdos9.Erdos9A ∩ Set.Iio (2 * M)).Finite :=
      (Set.finite_Iio (2 * M)).subset Set.inter_subset_right
    have hcard_ge : S_odd.card ≤ (Erdos9.Erdos9A ∩ Set.Iio (2 * M)).ncard := by
      have h1 := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun a b h => by omega)] at h1
      exact h1
    rw [hIio, Set.ncard_coe_finset, Finset.card_range]
    have hnat : 2 * M ≤ (2 * c) * (Erdos9.Erdos9A ∩ Set.Iio (2 * M)).ncard := by
      calc 2 * M ≤ 2 * (c * S_odd.card) := Nat.mul_le_mul_left 2 hMc
      _ = (2 * c) * S_odd.card := by ring
      _ ≤ (2 * c) * (Erdos9.Erdos9A ∩ Set.Iio (2 * M)).ncard := Nat.mul_le_mul_left _ hcard_ge
    have hc2_pos : (0 : ℝ) < 2 * (c : ℝ) := by positivity
    have hM2_pos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * M)
    rw [div_le_div_iff₀ hc2_pos hM2_pos]
    have hreal : ((2 * M : ℕ) : ℝ) ≤ (2 * (c : ℝ)) * ((Erdos9.Erdos9A ∩ Set.Iio (2 * M)).ncard : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal ⊢
    linarith
  have hbdd : atTop.IsBoundedUnder (· ≤ ·) (fun b => Erdos9.Erdos9A.partialDensity Set.univ b) := by
    refine ⟨1, ?_⟩
    rw [eventually_map, eventually_atTop]
    exact ⟨0, fun b _ => Set.partialDensity_le_one Erdos9.Erdos9A Set.univ b⟩
  have hle : (1 / (2 * (c : ℝ)) : ℝ) ≤ atTop.limsup (fun b => Erdos9.Erdos9A.partialDensity Set.univ b) :=
    Filter.le_limsup_of_frequently_le hfreq hbdd
  have hpos : (0 : ℝ) < 1 / (2 * (c : ℝ)) := by positivity
  exact lt_of_lt_of_le hpos hle
