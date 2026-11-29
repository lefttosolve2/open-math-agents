import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R1

-- Credit: @Oceanswave
/-! Cube-injectivity, `IsSidon`-image, and reciprocal-constant bridge
(`Erdos1206.erdos_1206.parts.i.R1.H1`). -/

open Filter

private lemma cube_injective : Function.Injective (fun n : ℕ => n ^ 3) :=
  (Nat.pow_left_strictMono (by norm_num : 3 ≠ 0)).injective

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R1.H1 := by
  rintro ⟨K, hK1, hA⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine ⟨(1 : ℝ) / (K : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN1
  obtain ⟨A, hAsub, hAsid, hAcard⟩ := hA N hN1
  refine ⟨A.image (fun n => n ^ 3), Finset.image_subset_image hAsub, ?_, ?_⟩
  · unfold IsSidon
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_image] at hi₁ hj₁ hi₂ hj₂
    obtain ⟨a, ha, rfl⟩ := hi₁
    obtain ⟨c, hc, rfl⟩ := hj₁
    obtain ⟨b, hb, rfl⟩ := hi₂
    obtain ⟨d, hd, rfl⟩ := hj₂
    rcases hAsid a ha b hb c hc d hd heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rw [Finset.card_image_of_injective A cube_injective]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK_pos]
    have hmul : (N : ℝ) ≤ (A.card : ℝ) * (K : ℝ) := by
      have : N ≤ A.card * K := by simpa [Nat.mul_comm] using hAcard
      exact_mod_cast this
    exact hmul
