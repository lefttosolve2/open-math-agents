import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R1

-- Step Erdos1206.erdos_1206.parts.i.R1.H1
-- Credit: @xor2k

open Filter

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R1.H1 := by
  rintro ⟨K, hK, hall⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine ⟨1 / (K : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨A, hAsub, hAsid, hAcard⟩ := hall N hN
  have hcube_inj : Function.Injective (fun n : ℕ => n ^ 3) :=
    (Nat.pow_left_strictMono (by omega : 3 ≠ 0)).injective
  refine ⟨A.image (fun n => n ^ 3), Finset.image_subset_image hAsub, ?_, ?_⟩
  · intro x hx y hy z hz w hw heq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    rcases hAsid a ha c hc b hb d hd heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rw [Finset.card_image_of_injective A hcube_inj]
    have hR : (N : ℝ) ≤ (K : ℝ) * (A.card : ℝ) := by exact_mod_cast hAcard
    rw [one_div, inv_mul_le_iff₀ hK_pos]
    exact hR
