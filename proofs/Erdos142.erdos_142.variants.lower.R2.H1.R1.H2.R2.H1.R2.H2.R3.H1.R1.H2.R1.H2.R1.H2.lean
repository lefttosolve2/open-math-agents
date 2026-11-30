import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R3.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R3.H1.R1.H2.R1.H2.R1
-- Credit: @joffewilliam
-- Take for D a largest class of [1, N] under x ↦ (⌊x / vᵢ⌋ mod 3). Two members never differ by a
-- d in [vᵢ, 2 vᵢ], so no popular difference occurs in D; then compare the power mean of the fibres.

open Finset

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro N k A hN _ v hv hcover hsmall
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → (Fin k → Fin 3), ∀ x i, (φ x i).val = (x / v i) % 3 :=
    ⟨fun x i => ⟨(x / v i) % 3, Nat.mod_lt _ (by norm_num)⟩, fun _ _ => rfl⟩
  obtain ⟨c, _, hmax⟩ := (Finset.univ : Finset (Fin k → Fin 3)).exists_max_image
    (fun c => ((Icc 1 N).filter (fun x => φ x = c)).card) Finset.univ_nonempty
  obtain ⟨D, hD⟩ : ∃ D : Finset ℕ, D = (Icc 1 N).filter (fun x => φ x = c) := ⟨_, rfl⟩
  have hDsub : D ⊆ Icc 1 N := by
    rw [hD]
    exact Finset.filter_subset _ _
  have hbig : N ≤ 3 ^ k * D.card := by
    have hsum : (Icc 1 N).card
        = ∑ c' : Fin k → Fin 3, ((Icc 1 N).filter (fun x => φ x = c')).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have hle := Finset.sum_le_card_nsmul Finset.univ
      (fun c' => ((Icc 1 N).filter (fun x => φ x = c')).card) D.card
      (fun c' _ => by
        rw [hD]
        exact hmax c' (Finset.mem_univ _))
    rw [← hsum, Nat.card_Icc, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, smul_eq_mul] at hle
    omega
  have hDpos : 0 < D.card := by
    rcases Nat.eq_zero_or_pos D.card with h | h
    · rw [h, Nat.mul_zero] at hbig
      omega
    · exact h
  have hzero : ∀ d ∈ Icc 1 N, (A.filter fun x => x + d ∈ A ∧ x + 2 * d ∈ A).card
      * (D.filter fun x => x + d ∈ D ∧ x + 2 * d ∈ D).card = 0 := by
    intro d hd
    rcases Nat.eq_zero_or_pos (A.filter fun x => x + d ∈ A ∧ x + 2 * d ∈ A).card with h | h
    · rw [h, Nat.zero_mul]
    · obtain ⟨i, h1, h2⟩ := hcover d hd h
      have : (D.filter fun x => x + d ∈ D ∧ x + 2 * d ∈ D) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun x hx hcon => ?_
        have a : φ x = c := by
          rw [hD] at hx
          exact (Finset.mem_filter.1 hx).2
        have b : φ (x + d) = c := by
          have := hcon.1
          rw [hD] at this
          exact (Finset.mem_filter.1 this).2
        have e : (x / v i) % 3 = ((x + d) / v i) % 3 := by
          rw [← hφ, ← hφ, a, b]
        have low : x / v i + 1 ≤ (x + d) / v i := by
          rw [← Nat.add_div_right x (hv i)]
          exact Nat.div_le_div_right (by omega)
        have high : (x + d) / v i ≤ x / v i + 2 := by
          rw [← Nat.add_mul_div_right x 2 (hv i)]
          exact Nat.div_le_div_right (by omega)
        omega
      rw [this, Finset.card_empty, Nat.mul_zero]
  refine ⟨D, hDsub, Finset.card_pos.1 hDpos, ?_⟩
  rw [Finset.sum_eq_zero hzero, Nat.add_zero]
  set F : ℕ → ℕ := fun t => (A.filter fun a => ∃ y ∈ D, a + y = t).card with hF
  have hmass : ∑ t ∈ Icc 2 (2 * N), F t = A.card * D.card := by
    have h1 : ∑ t ∈ Icc 2 (2 * N), F t
        = ∑ a ∈ A, ((Icc 2 (2 * N)).filter (fun t => ∃ y ∈ D, a + y = t)).card := by
      simp only [hF, Finset.card_filter]
      exact Finset.sum_comm
    have h2 : ∀ a ∈ A, (Icc 2 (2 * N)).filter (fun t => ∃ y ∈ D, a + y = t)
        = D.image (fun y => a + y) := by
      intro a ha
      ext t
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · exact fun h => h.2
      · rintro ⟨y, hy, rfl⟩
        have a1 := Finset.mem_Icc.1 (‹A ⊆ Icc 1 N› ha)
        have y1 := Finset.mem_Icc.1 (hDsub hy)
        exact ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, y, hy, rfl⟩
    rw [h1, Finset.sum_congr rfl fun a ha => by
      rw [h2 a ha, Finset.card_image_of_injective _ (add_right_injective a)],
      Finset.sum_const, smul_eq_mul]
  have hpow : (A.card * D.card) ^ 3 ≤ (2 * N) ^ 2 * ∑ t ∈ Icc 2 (2 * N), F t ^ 3 := by
    have h := pow_sum_le_card_mul_sum_pow (s := Icc 2 (2 * N)) (f := F)
      (fun _ _ => Nat.zero_le _) 2
    rw [hmass] at h
    refine h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ 2))
    rw [Nat.card_Icc, Nat.cast_id]
    omega
  have hAN : A.card * N ≤ 9 * D.card ^ 2 := by
    have h1 : N ^ 2 ≤ (3 ^ k) ^ 2 * D.card ^ 2 := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hbig 2
    have h2 : A.card * N * N ≤ 9 * D.card ^ 2 * N := by
      calc A.card * N * N = A.card * N ^ 2 := by ring
        _ ≤ A.card * ((3 ^ k) ^ 2 * D.card ^ 2) := Nat.mul_le_mul_left _ h1
        _ = A.card * (3 ^ k) ^ 2 * D.card ^ 2 := by ring
        _ ≤ 9 * N * D.card ^ 2 := Nat.mul_le_mul_right _ hsmall
        _ = 9 * D.card ^ 2 * N := by ring
    exact Nat.le_of_mul_le_mul_right h2 hN
  have final : A.card ^ 3 * (A.card * D.card) * N
      ≤ 36 * N * (∑ t ∈ Icc 2 (2 * N), F t ^ 3) * N := by
    calc A.card ^ 3 * (A.card * D.card) * N
        = A.card ^ 3 * D.card * (A.card * N) := by ring
      _ ≤ A.card ^ 3 * D.card * (9 * D.card ^ 2) := Nat.mul_le_mul_left _ hAN
      _ = 9 * (A.card * D.card) ^ 3 := by ring
      _ ≤ 9 * ((2 * N) ^ 2 * ∑ t ∈ Icc 2 (2 * N), F t ^ 3) := Nat.mul_le_mul_left _ hpow
      _ = 36 * N * (∑ t ∈ Icc 2 (2 * N), F t ^ 3) * N := by ring
  exact Nat.le_of_mul_le_mul_right final hN
