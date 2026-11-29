import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R2.H2.R2.H1
-- Credit: @Kaarssteun

open scoped Pointwise

/-- A set in `[1, N]` with no `k`-term progression keeps its size and stays progression-free modulo `p > 2N`. -/
theorem oma142_zmod_lift (k N p : ℕ) (hk : 2 ≤ k) (hp : 2 * N < p) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧
        ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  classical
  have : NeZero p := ⟨by omega⟩
  refine ⟨?_, ?_⟩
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

/-- A set with no four-term progression (as a set predicate) has none of the form `a, a+d, a+2d, a+3d`. -/
theorem oma142_apfree_bridge (A : Finset ℕ) (h : (A : Set ℕ).IsAPOfLengthFree 4) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  have hsub : {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < 4)} ⊆ (A : Set ℕ) := by
    rintro x ⟨n, hn, rfl⟩
    have hn' : n < 4 := by exact_mod_cast hn
    simpa using hmem n hn'
  have hset : {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < 4)} =
      (((Finset.range 4).image (fun n => a + n * d) : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      smul_eq_mul]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩
  have hcard : ((Finset.range 4).image (fun n => a + n * d)).card = 4 := by
    rw [Finset.card_image_of_injective _ (fun m n hmn =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hmn)), Finset.card_range]
  have hAP : Set.IsAPOfLength {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < 4)} 4 := by
    refine ⟨a, d, ?_, rfl⟩
    rw [hset, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, hcard]
    rfl
  have h4 : (4 : ℕ∞) ≤ 1 := h _ hsub hAP
  have h5 : (4 : ℕ) ≤ 1 := by exact_mod_cast h4
  omega

/-- The fourth power of the size is at most (number of sums) times (number of additive quadruples). -/
theorem oma142_energy (A : Finset ℕ) :
    A.card ^ 4 ≤ ((A ×ˢ A).image (fun p => p.1 + p.2)).card *
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
  have h1 := Finset.le_card_add_mul_addEnergy A A
  have h2 : (A ×ˢ A).image (fun p => p.1 + p.2) = A + A := Finset.image_add_product
  have h3 : (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
      Finset.addEnergy A A := by
    unfold Finset.addEnergy
    refine Finset.card_nbij' (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))) ?_ ?_ ?_ ?_
    · intro q hq
      have h := Finset.mem_coe.mp hq
      apply Finset.mem_coe.mpr
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
      simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨⟨h.1.1.1, h.1.2.1⟩, h.1.1.2, h.1.2.2⟩, h.2⟩
    · intro q hq
      have h := Finset.mem_coe.mp hq
      apply Finset.mem_coe.mpr
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
      simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨⟨h.1.1.1, h.1.2.1⟩, h.1.1.2, h.1.2.2⟩, h.2⟩
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
      rfl
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
      rfl
  rw [h2, h3]
  calc A.card ^ 4 = A.card ^ 2 * A.card ^ 2 := by ring
    _ ≤ (A + A).card * Finset.addEnergy A A := h1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2_H2_R2.H1 := by
  intro N hN A hA hfree
  refine ⟨oma142_energy A, ?_⟩
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hb := oma142_zmod_lift 4 N p (by norm_num) hlt A hA (oma142_apfree_bridge A hfree)
  exact ⟨p, hp, hlt, by omega, hb.1, hb.2⟩
