import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2_H1_R1

-- Step Erdos396.erdos_396.R6.H2.R1.H1.R1.H1.R2.H1.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R6.H2.R1.H1.R1.H1.R2.H1.R1
-- Credit: @NathanNT
-- H2 := ∀ M : ℕ, 0 < M → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 0 < K ∧     ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ range N → 0 ∉ A →       (∀ a ∈ A, ∀ b : ℕ, b ∣ a → b ∈ A) →       (A.card : ℝ) ≤ ε * N + K * ((A.filter fun n => n.Coprime M).card : ℝ)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2_H1_R1.H2 := by
  classical
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM ε hε
    by_cases h1 : M = 1
    · subst M
      refine ⟨1, Nat.one_pos, ?_⟩
      intro N A _ _ _
      simpa using (show (A.card : ℝ) ≤ ε * N + A.card from
        le_add_of_nonneg_left (by positivity))
    obtain ⟨p, hp, m, hm⟩ := Nat.exists_prime_and_dvd h1
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hm; omega)
    have hlt : m < M := by
      rw [hm]
      exact lt_mul_of_one_lt_left hm0 hp.one_lt
    -- Discard the multiples of p^k. The other elements form at most k layers.
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
    have hk0 : 0 < (k : ℝ) := lt_trans (by positivity) hk
    have hkpos : 0 < k := by exact_mod_cast hk0
    have hpower : 2 ≤ ε * (p ^ k : ℕ) := by
      have hkpower : k ≤ p ^ k :=
        (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left hp.two_le k)
      rw [mul_comm]
      exact (div_le_iff₀ hε).mp (hk.le.trans (by exact_mod_cast hkpower))
    obtain ⟨K, hK, bound⟩ := ih m hlt hm0 (ε / (2 * k)) (by positivity)
    refine ⟨k * K, Nat.mul_pos hkpos hK, ?_⟩
    intro N A sub nz closed
    let B := A.filter (fun n => n.Coprime p)
    have hsub : B ⊆ A := Finset.filter_subset _ _
    have hclosed : ∀ a ∈ B, ∀ b : ℕ, b ∣ a → b ∈ B := by
      intro a ha b hba
      obtain ⟨ha', hcp⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨closed a ha' b hba, hcp.of_dvd_left hba⟩
    have hB := bound N B (hsub.trans sub) (fun h => nz (hsub h)) hclosed
    have eq : B.filter (fun n => n.Coprime m) = A.filter (fun n => n.Coprime M) := by
      ext n
      simp only [B, Finset.mem_filter, hm, Nat.coprime_mul_iff_right, and_assoc]
    rw [eq] at hB
    let d := N / p ^ k
    have cover : A ⊆ ((Finset.range k ×ˢ B).image (fun t => p ^ t.1 * t.2)) ∪
        ((Finset.Icc 1 d).image (fun j => p ^ k * j)) := by
      intro a ha
      have hane : a ≠ 0 := by rintro rfl; exact nz ha
      obtain ⟨e, b, hb, hab⟩ := Nat.exists_eq_pow_mul_and_not_dvd hane p hp.ne_one
      apply Finset.mem_union.mpr
      by_cases he : e < k
      · have hbA := closed a ha b (hab ▸ dvd_mul_left b (p ^ e))
        have hbB : b ∈ B := Finset.mem_filter.mpr ⟨hbA, (hp.coprime_iff_not_dvd.mpr hb).symm⟩
        exact Or.inl (Finset.mem_image.mpr
          ⟨(e, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr he, hbB⟩, hab.symm⟩)
      · have hd : p ^ k ∣ a := by
          rw [hab]
          exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : k ≤ e)) b
        obtain ⟨j, hj⟩ := hd
        have hj0 : 0 < j := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hj; contradiction)
        have hjd : j ≤ d := by
          apply (Nat.le_div_iff_mul_le (pow_pos hp.pos k)).mpr
          rw [mul_comm, ← hj]
          exact (Finset.mem_range.mp (sub ha)).le
        exact Or.inr (Finset.mem_image.mpr
          ⟨j, Finset.mem_Icc.mpr ⟨hj0, hjd⟩, hj.symm⟩)
    have count : A.card ≤ k * B.card + d := by
      have h := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
      simpa using h
    have hd : d * p ^ k ≤ N := Nat.div_mul_le_self N _
    have htail : 2 * (d : ℝ) ≤ ε * N := by
      calc
        _ ≤ (ε * (p ^ k : ℕ)) * (d : ℝ) := mul_le_mul_of_nonneg_right hpower (by positivity)
        _ = ε * (↑(d * p ^ k) : ℝ) := by push_cast; ring
        _ ≤ ε * N := mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hε.le
    have hmain := mul_le_mul_of_nonneg_left hB hk0.le
    have simplify : (k : ℝ) * (ε / (2 * k) * N) = ε * N / 2 := by field_simp
    rw [mul_add, simplify] at hmain
    have hc : (A.card : ℝ) ≤ k * (B.card : ℝ) + d := by exact_mod_cast count
    push_cast
    linarith
