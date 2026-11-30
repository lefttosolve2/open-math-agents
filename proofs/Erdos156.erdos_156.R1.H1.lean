import OMAReductions.R_Erdos156_erdos_156_R1

-- Step Erdos156.erdos_156.R1.H1: hypothesis H1 of reduction Erdos156.erdos_156.R1
-- Credit: @Tarard
-- H1 := (∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N →       ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card ^ 3 ≤ C ^ 3 * N ∧         (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → a = c ∨ a = d) ∧         ∀ x ∈ Finset.Icc 1 N, x ∉ A →           (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, x + a = b + c) ∨           (∃ a ∈ A, ∃ b ∈ A, 2 * x = a + b)) →   (fun N ↦ (Erdos156.minMaximalSidonSet N : ℝ)) =O[atTop] (fun N ↦ (N : ℝ) ^ (1 / 3 : ℝ))

theorem OMA.solution : OMA.R_Erdos156_erdos_156_R1.H1 := by
  unfold OMA.R_Erdos156_erdos_156_R1.H1
  rintro ⟨C, N₀, _hC, h⟩
  apply Asymptotics.IsBigO.of_bound (C : ℝ)
  refine Filter.eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
  obtain ⟨A, hAsub, hcard, hSid, hcov⟩ := h N hN
  have hmax : Set.IsMaximalSidonSetIn (A : Set ℕ) N := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hx' : x ∈ Finset.Icc 1 N := hAsub (Finset.mem_coe.mp hx)
      rw [Finset.mem_Icc] at hx'
      exact Set.mem_Icc.mpr hx'
    · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
      rcases hSid i₁ (Finset.mem_coe.mp hi₁) i₂ (Finset.mem_coe.mp hi₂)
          j₁ (Finset.mem_coe.mp hj₁) j₂ (Finset.mem_coe.mp hj₂) heq with h1 | h1
      · left
        exact ⟨h1, by omega⟩
      · right
        exact ⟨h1, by omega⟩
    · intro x hx hxA hS
      have hxA' : x ∉ A := fun hm => hxA (Finset.mem_coe.mpr hm)
      have hxI : x ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr (Set.mem_Icc.mp hx)
      have hxS : x ∈ (A : Set ℕ) ∪ {x} := Set.mem_union_right _ (Set.mem_singleton x)
      rcases hcov x hxI hxA' with ⟨a, ha, b, hb, c, hc, habc⟩ | ⟨a, ha, b, hb, hab⟩
      · have haS : a ∈ (A : Set ℕ) ∪ {x} := Set.mem_union_left _ (Finset.mem_coe.mpr ha)
        have hbS : b ∈ (A : Set ℕ) ∪ {x} := Set.mem_union_left _ (Finset.mem_coe.mpr hb)
        have hcS : c ∈ (A : Set ℕ) ∪ {x} := Set.mem_union_left _ (Finset.mem_coe.mpr hc)
        rcases hS x hxS b hbS a haS c hcS habc with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxA' (by rw [h1]; exact hb)
        · exact hxA' (by rw [h1]; exact hc)
      · have haS : a ∈ (A : Set ℕ) ∪ {x} := Set.mem_union_left _ (Finset.mem_coe.mpr ha)
        have hbS : b ∈ (A : Set ℕ) ∪ {x} := Set.mem_union_left _ (Finset.mem_coe.mpr hb)
        have hxx : x + x = a + b := by omega
        rcases hS x hxS a haS x hxS b hbS hxx with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxA' (by rw [h1]; exact ha)
        · exact hxA' (by rw [h1]; exact hb)
  have hle : Erdos156.minMaximalSidonSet N ≤ A.card := by
    unfold Erdos156.minMaximalSidonSet
    apply Nat.sInf_le
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨A, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hAsub, hmax⟩
  have hN0 : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hcube : ((N:ℝ) ^ (1/3:ℝ)) ^ 3 = (N:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    norm_num
  have hA3 : (A.card:ℝ) ^ 3 ≤ ((C:ℝ) * (N:ℝ) ^ (1/3:ℝ)) ^ 3 := by
    rw [mul_pow, hcube]
    exact_mod_cast hcard
  have ht0 : (0:ℝ) ≤ (N:ℝ) ^ (1/3:ℝ) := Real.rpow_nonneg hN0 _
  have hy0 : (0:ℝ) ≤ (C:ℝ) * (N:ℝ) ^ (1/3:ℝ) := mul_nonneg (Nat.cast_nonneg C) ht0
  have hAle : (A.card:ℝ) ≤ (C:ℝ) * (N:ℝ) ^ (1/3:ℝ) := by
    by_contra hlt
    push_neg at hlt
    have hx0 : (0:ℝ) < (A.card:ℝ) := lt_of_le_of_lt hy0 hlt
    have hq : (0:ℝ) < (A.card:ℝ) ^ 2 + (A.card:ℝ) * ((C:ℝ) * (N:ℝ) ^ (1/3:ℝ))
        + ((C:ℝ) * (N:ℝ) ^ (1/3:ℝ)) ^ 2 := by
      have e1 := pow_pos hx0 2
      have e2 := mul_nonneg hx0.le hy0
      have e3 := sq_nonneg ((C:ℝ) * (N:ℝ) ^ (1/3:ℝ))
      linarith
    have hprod := mul_pos (sub_pos.mpr hlt) hq
    nlinarith [hprod, hA3]
  show ‖(Erdos156.minMaximalSidonSet N : ℝ)‖ ≤ (C:ℝ) * ‖(N:ℝ) ^ (1/3:ℝ)‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg (Erdos156.minMaximalSidonSet N)),
    Real.norm_of_nonneg ht0]
  calc (Erdos156.minMaximalSidonSet N : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hle
    _ ≤ (C:ℝ) * (N:ℝ) ^ (1/3:ℝ) := hAle
