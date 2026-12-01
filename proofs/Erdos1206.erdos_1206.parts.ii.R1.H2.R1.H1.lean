import OMAReductions.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1

namespace OMA.P_Erdos1206_R1_H2_R1_H1

open scoped Classical

private lemma pair_eq_of_cube_sum_eq {f : ℕ → ℕ} (hf_mono : StrictMono f)
    (hf_sidon : ∀ i j k l : ℕ, i < k → k ≤ l → l < j →
      (f i) ^ 3 + (f j) ^ 3 ≠ (f k) ^ 3 + (f l) ^ 3)
    {m₁ M₁ m₂ M₂ : ℕ} (h₂ : m₂ ≤ M₂) (hm : m₁ ≤ m₂)
    (heq : (f m₁) ^ 3 + (f M₁) ^ 3 = (f m₂) ^ 3 + (f M₂) ^ 3) :
    m₁ = m₂ ∧ M₁ = M₂ := by
  have hcube : StrictMono (fun n => (f n) ^ 3) := by
    intro a b hab
    exact Nat.pow_lt_pow_left (hf_mono hab) (by norm_num)
  rcases eq_or_lt_of_le hm with rfl | hlt
  · refine ⟨rfl, ?_⟩
    have hM : (f M₁) ^ 3 = (f M₂) ^ 3 := by omega
    exact hcube.injective hM
  · exfalso
    rcases le_or_gt M₁ M₂ with hM | hM
    · have hlt₁ : (f m₁) ^ 3 < (f m₂) ^ 3 := hcube hlt
      have hle₂ : (f M₁) ^ 3 ≤ (f M₂) ^ 3 := hcube.monotone hM
      omega
    · exact hf_sidon m₁ M₁ m₂ M₂ hlt h₂ hM heq

theorem solution : OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1.H1 := by
  rintro ⟨f, hf_mono, hf_sidon, K, K₀, hK_pos, hf_bound⟩
  refine ⟨Set.range f, ?_, 2 * K, 2 * K * (K₀ + 1) + 1, by omega, ?_⟩
  · rintro a ⟨i₁, rfl⟩ b ⟨j₁, rfl⟩ c ⟨k₁, rfl⟩ d ⟨l₁, rfl⟩ heq
    have hsum :
        (f (min i₁ j₁)) ^ 3 + (f (max i₁ j₁)) ^ 3 =
          (f (min k₁ l₁)) ^ 3 + (f (max k₁ l₁)) ^ 3 := by
      have h1 : (f (min i₁ j₁)) ^ 3 + (f (max i₁ j₁)) ^ 3 = (f i₁) ^ 3 + (f j₁) ^ 3 := by
        rcases le_total i₁ j₁ with h | h <;> simp [h, add_comm]
      have h2 : (f (min k₁ l₁)) ^ 3 + (f (max k₁ l₁)) ^ 3 = (f k₁) ^ 3 + (f l₁) ^ 3 := by
        rcases le_total k₁ l₁ with h | h <;> simp [h, add_comm]
      omega
    have hp : min i₁ j₁ = min k₁ l₁ ∧ max i₁ j₁ = max k₁ l₁ := by
      rcases le_total (min i₁ j₁) (min k₁ l₁) with hm | hm
      · exact pair_eq_of_cube_sum_eq hf_mono hf_sidon min_le_max hm hsum
      · have hp' := pair_eq_of_cube_sum_eq hf_mono hf_sidon min_le_max hm hsum.symm
        exact ⟨hp'.1.symm, hp'.2.symm⟩
    have hidx : (i₁ = k₁ ∧ j₁ = l₁) ∨ (i₁ = l₁ ∧ j₁ = k₁) := by omega
    rcases hidx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · intro N hN
    set m := (N - 1) / K
    have hm_ge : 2 * (K₀ + 1) ≤ m := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc
        2 * (K₀ + 1) * K = 2 * K * (K₀ + 1) := by ring
        _ ≤ N - 1 := by omega
    have hK₀_le_m : K₀ ≤ m := by omega
    have hN_le : N ≤ K * (m + 1) := by
      have hlt : N - 1 < K * (m + 1) := Nat.lt_mul_div_succ (N - 1) (by omega)
      omega
    have hKm_le : K * m ≤ N - 1 := Nat.mul_div_le (N - 1) K
    have hsub : (Finset.Icc K₀ m).image f ⊆ (Finset.range N).filter (· ∈ Set.range f) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨k, rfl⟩⟩
      have hfk : f k ≤ K * k := hf_bound k hk.1
      have hKk : K * k ≤ K * m := Nat.mul_le_mul_left K hk.2
      omega
    have hcard : m + 1 - K₀ ≤ ((Finset.range N).filter (· ∈ Set.range f)).card := by
      calc
        m + 1 - K₀ = (Finset.Icc K₀ m).card := (Nat.card_Icc K₀ m).symm
        _ = ((Finset.Icc K₀ m).image f).card := (Finset.card_image_of_injective _ hf_mono.injective).symm
        _ ≤ ((Finset.range N).filter (· ∈ Set.range f)).card := Finset.card_le_card hsub
    have hstep : m + 1 ≤ 2 * (m + 1 - K₀) := by omega
    calc
      N ≤ K * (m + 1) := hN_le
      _ ≤ K * (2 * (m + 1 - K₀)) := Nat.mul_le_mul_left K hstep
      _ = 2 * K * (m + 1 - K₀) := by ring
      _ ≤ 2 * K * ((Finset.range N).filter (· ∈ Set.range f)).card := Nat.mul_le_mul_left (2 * K) hcard

end OMA.P_Erdos1206_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1.H1 :=
  OMA.P_Erdos1206_R1_H2_R1_H1.solution
