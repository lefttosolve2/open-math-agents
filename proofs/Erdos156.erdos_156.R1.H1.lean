import OMAReductions.R_Erdos156_erdos_156_R1

/-! Proof of H1. -/

open Filter

theorem OMA.solution : OMA.R_Erdos156_erdos_156_R1.H1 := by
  rintro ⟨C, N₀, hC1, hmain⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩⟩
  obtain ⟨A, hAsub, hAcube, hAsid, hAmax⟩ := hmain N hN
  have hIsSid : IsSidon (A : Set ℕ) := by
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
    rcases hAsid i₁ hi₁ i₂ hi₂ j₁ hj₁ j₂ hj₂ heq with rfl | rfl
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr ⟨rfl, by omega⟩
  have hMaxSid : Set.IsMaximalSidonSetIn (A : Set ℕ) N := by
    refine ⟨fun x hx => by simpa [Finset.mem_Icc] using hAsub hx, hIsSid, fun x hx hxnot hsid_x => ?_⟩
    have hx' : x ∈ Finset.Icc 1 N := by simpa [Finset.mem_Icc] using hx
    have hxnot' : x ∉ A := by simpa using hxnot
    rcases hAmax x hx' hxnot' with ⟨a, ha, b, hb, c, hc, heq⟩ | ⟨a, ha, b, hb, heq⟩
    · have hres := hsid_x x (Or.inr rfl) b (Or.inl hb) a (Or.inl ha) c (Or.inl hc) heq
      rcases hres with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hxnot' hb
      · exact hxnot' hc
    · have hres := hsid_x x (Or.inr rfl) a (Or.inl ha) x (Or.inr rfl) b (Or.inl hb) (by omega)
      rcases hres with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hxnot' ha
      · exact hxnot' hb
  have hle_card : Erdos156.minMaximalSidonSet N ≤ A.card := by
    classical
    unfold Erdos156.minMaximalSidonSet
    apply Nat.sInf_le
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨A, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hAsub, hMaxSid⟩
  have hcube_m : (Erdos156.minMaximalSidonSet N) ^ 3 ≤ C ^ 3 * N :=
    le_trans (Nat.pow_le_pow_left hle_card 3) hAcube
  have hcube_r : ((Erdos156.minMaximalSidonSet N : ℝ)) ^ 3 ≤ ((C : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
    exact_mod_cast hcube_m
  have hrhs_nn : 0 ≤ (C : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hle_r : (Erdos156.minMaximalSidonSet N : ℝ) ≤ (C : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have : ((C : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < ((Erdos156.minMaximalSidonSet N : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hlt hrhs_nn (by omega : 3 ≠ 0)
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
  exact hle_r
