import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R2.H2.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R2.H2.R3
-- Credit: @TKainZero
-- H1 := ∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p), (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) → E.card ≤ Erdos142.r k p
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2_H2_R3.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2_H2_R3.H1
  intro k p hk hp E hE
  haveI : NeZero p := ⟨by omega⟩
  set S : Finset ℕ := E.image (fun x => x.val + 1) with hSdef
  have hinj : Set.InjOn (fun x : ZMod p => x.val + 1) E := by
    intro x _ y _ h
    exact ZMod.val_injective p (by simpa using h)
  have hcard : S.card = E.card := Finset.card_image_of_injOn hinj
  have hsub : S ⊆ Finset.Icc 1 p := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_Icc]
    have := ZMod.val_lt x
    omega
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    intro t ht hap
    exfalso
    obtain ⟨a, d, hc, heq⟩ := hap
    have hmem : ∀ i < k, a + i * d ∈ S := by
      intro i hi
      have : a + i • d ∈ t := by rw [heq]; exact ⟨i, by exact_mod_cast hi, rfl⟩
      exact ht (by simpa [smul_eq_mul] using this)
    have hd : d ≠ 0 := by
      rintro rfl
      have hsub1 : t ⊆ {a} := by
        rw [heq]
        rintro x ⟨n, -, rfl⟩
        simp
      have h2 := Set.encard_le_encard hsub1
      rw [Set.encard_singleton, ← ENat.card_coe_set_eq, hc] at h2
      norm_cast at h2
      omega
    have hb : ∀ i < k, 1 ≤ a + i * d ∧ a + i * d ≤ p := fun i hi =>
      Finset.mem_Icc.mp (hsub (hmem i hi))
    have h0 := hb 0 (by omega)
    have h1 := hb 1 (by omega)
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    have hdp : d < p := by omega
    apply hE
    refine ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), ?_, ?_⟩
    · intro hz
      rw [ZMod.natCast_eq_zero_iff] at hz
      exact hd (Nat.eq_zero_of_dvd_of_lt hz hdp)
    · intro i hi
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hmem i hi)
      have hb' := hb i hi
      have hxv : x.val = a - 1 + i * d := by omega
      have hx' : x = ((a - 1 + i * d : ℕ) : ZMod p) := by
        rw [← hxv, ZMod.natCast_zmod_val]
      rw [hx'] at hx
      convert hx using 1
      push_cast
      ring
  rw [← hcard]
  show S.card ≤ Set.IsAPOfLengthFree.maxCard k p
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨p, ?_⟩
    rintro _ ⟨T, hT, -, rfl⟩
    simpa using Finset.card_le_card hT
  · exact ⟨S, hsub, hfree, rfl⟩
