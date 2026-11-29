import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R2_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R2.H2.R1.H1
-- Credit: @Kaarssteun

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R2_H2_R1.H1 := by
  intro k N p hk hp S hS hfree
  classical
  have : NeZero p := ⟨by omega⟩
  refine ⟨S.image (fun x : ℕ => (x : ZMod p)), ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := Finset.mem_Icc.mp (hS hx)
    have hy' := Finset.mem_Icc.mp (hS hy)
    have h := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h
  · rintro ⟨a, d, hd, hAP⟩
    have hex : ∀ i : ℕ, ∃ x : ℕ, i < k → (x ∈ S ∧ (x : ZMod p) = a + (i : ZMod p) * d) := by
      intro i
      by_cases hi : i < k
      · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hAP i hi)
        exact ⟨x, fun _ => ⟨hx, hxe⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose x hx using hex
    have hb : ∀ i, i < k → 1 ≤ x i ∧ x i ≤ N := fun i hi => Finset.mem_Icc.mp (hS (hx i hi).1)
    obtain ⟨D, hD⟩ : ∃ D : ℤ, D = (x 1 : ℤ) - (x 0 : ℤ) := ⟨_, rfl⟩
    have hstep : ∀ i, i + 1 < k → (x (i + 1) : ℤ) - (x i : ℤ) = D := by
      intro i hi
      have h1 := (hx (i + 1) hi).2
      have h2 := (hx i (by omega)).2
      have h3 := (hx 1 (by omega)).2
      have h4 := (hx 0 (by omega)).2
      have hz : (((x (i + 1) : ℤ) - (x i : ℤ) - D : ℤ) : ZMod p) = 0 := by
        rw [hD]
        push_cast
        simp only [h1, h2, h3, h4]
        push_cast
        ring
      obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
      have b1 := hb (i + 1) hi
      have b2 := hb i (by omega)
      have b3 := hb 1 (by omega)
      have b4 := hb 0 (by omega)
      have hc0 : c = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have h5 : (p : ℤ) * c ≤ (p : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg p)
          omega
        · have h5 : (p : ℤ) * 1 ≤ (p : ℤ) * c :=
            mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg p)
          omega
      rw [hc0, mul_zero] at hc
      omega
    have hform : ∀ i, i < k → (x i : ℤ) = (x 0 : ℤ) + (i : ℤ) * D := by
      intro i
      induction i with
      | zero =>
        intro _
        simp
      | succ j ih =>
        intro hj
        have h1 := hstep j hj
        have h2 := ih (by omega)
        push_cast
        linarith
    have hD0 : D ≠ 0 := by
      intro h0
      have e : x 1 = x 0 := by omega
      have h3 := (hx 1 (by omega)).2
      have h4 := (hx 0 (by omega)).2
      rw [e] at h3
      exact hd (by simpa using h4.symm.trans h3)
    apply hfree
    rcases lt_or_gt_of_ne hD0 with hneg | hpos
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = -D := ⟨(-D).toNat, Int.toNat_of_nonneg (by omega)⟩
      refine ⟨x (k - 1), m, by omega, ?_⟩
      intro i hi
      have h1 := hform (k - 1 - i) (by omega)
      have h2 := hform (k - 1) (by omega)
      have e : x (k - 1) + i * m = x (k - 1 - i) := by
        have hc1 : ((k - 1 - i : ℕ) : ℤ) = (k : ℤ) - 1 - i := by omega
        have hc2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        rw [hc1] at h1
        rw [hc2] at h2
        have h6 : ((x (k - 1) + i * m : ℕ) : ℤ) = (x (k - 1 - i) : ℤ) := by
          push_cast
          rw [h1, h2, hm]
          ring
        exact_mod_cast h6
      rw [e]
      exact (hx _ (by omega)).1
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = D := ⟨D.toNat, Int.toNat_of_nonneg (by omega)⟩
      refine ⟨x 0, m, by omega, ?_⟩
      intro i hi
      have h1 := hform i hi
      have e : x 0 + i * m = x i := by
        have h6 : ((x 0 + i * m : ℕ) : ℤ) = (x i : ℤ) := by
          push_cast
          rw [h1, hm]
        exact_mod_cast h6
      rw [e]
      exact (hx i hi).1
