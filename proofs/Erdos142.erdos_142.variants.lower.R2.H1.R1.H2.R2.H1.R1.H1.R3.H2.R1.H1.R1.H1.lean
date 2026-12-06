import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R3.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R3.H2.R1.H1.R1
-- Credit: @TKainZero
-- H1 := ∀ N : ℕ, 2 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →     (S : Set ℕ).IsAPOfLengthFree 4 →     4 * S.card ≤ 3 * (N + 3) ∧     ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧       (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧       ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →         a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p))

lemma oma_not_free {S : Set ℕ} (a d : ℕ) (hd : 0 < d)
    (h0 : a ∈ S) (h1 : a + d ∈ S) (h2 : a + 2 * d ∈ S) (h3 : a + 3 * d ∈ S) :
    ¬ S.IsAPOfLengthFree 4 := by
  intro hf
  have key := hf (({a, a + d, a + 2 * d, a + 3 * d} : Finset ℕ) : Set ℕ) ?_ ⟨a, d, ?_, ?_⟩
  · norm_num at key
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_pair (by omega)]
    rfl
  · ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, smul_eq_mul]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by norm_num, by ring⟩
      · exact ⟨1, by norm_num, by ring⟩
      · exact ⟨2, by norm_num, by ring⟩
      · exact ⟨3, by norm_num, by ring⟩
    · rintro ⟨n, hn, rfl⟩
      have : n < 4 := by exact_mod_cast hn
      interval_cases n <;> simp

lemma oma_card_bound (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree 4) : 4 * S.card ≤ 3 * (N + 3) := by
  have hmap : ∀ x ∈ S, (fun x => (x - 1) / 4) x ∈ Finset.range ((N + 3) / 4) := by
    intro x hx
    have := hS hx
    simp only [Finset.mem_Icc] at this
    simp only [Finset.mem_range]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hfib : ∀ j ∈ Finset.range ((N + 3) / 4),
      (S.filter fun x => (x - 1) / 4 = j).card ≤ 3 := by
    intro j _
    by_contra hc
    push Not at hc
    have hsub : S.filter (fun x => (x - 1) / 4 = j) ⊆ Finset.Icc (4 * j + 1) (4 * j + 4) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have := hS hx.1
      simp only [Finset.mem_Icc] at this ⊢
      omega
    have hcard : (Finset.Icc (4 * j + 1) (4 * j + 4)).card = 4 := by
      simp only [Nat.card_Icc]; omega
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : ∀ x, 4 * j + 1 ≤ x → x ≤ 4 * j + 4 → x ∈ (S : Set ℕ) := by
      intro x h1 h2
      have : x ∈ Finset.Icc (4 * j + 1) (4 * j + 4) := Finset.mem_Icc.mpr ⟨h1, h2⟩
      rw [← heq, Finset.mem_filter] at this
      exact Finset.mem_coe.mpr this.1
    exact oma_not_free (4 * j + 1) 1 one_pos (hmem _ (by omega) (by omega))
      (hmem _ (by omega) (by omega)) (hmem _ (by omega) (by omega)) (hmem _ (by omega) (by omega)) hf
  calc 4 * ∑ j ∈ Finset.range ((N + 3) / 4), (S.filter fun x => (x - 1) / 4 = j).card
      ≤ 4 * ∑ j ∈ Finset.range ((N + 3) / 4), 3 := by
        gcongr with j hj; exact hfib j hj
    _ ≤ 3 * (N + 3) := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
        omega

lemma oma_cast_inj {p u v : ℕ} (hu : u < p) (hv : v < p) (h : (u : ZMod p) = v) : u = v := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R1_H1_R1.H1
  intro N hN S hS hf
  refine ⟨oma_card_bound N S hS hf, ?_⟩
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hbd : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.mp (hS hx)
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) S := by
    intro x hx y hy hxy
    have := hbd x hx; have := hbd y hy
    exact oma_cast_inj (by omega) (by omega) hxy
  refine ⟨p, hp, hlt, by omega, Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, h⟩
  obtain ⟨x0, hx0, e0⟩ := Finset.mem_image.mp (h 0 (by norm_num))
  obtain ⟨x1, hx1, e1⟩ := Finset.mem_image.mp (h 1 (by norm_num))
  obtain ⟨x2, hx2, e2⟩ := Finset.mem_image.mp (h 2 (by norm_num))
  obtain ⟨x3, hx3, e3⟩ := Finset.mem_image.mp (h 3 (by norm_num))
  have b0 := hbd x0 hx0; have b1 := hbd x1 hx1; have b2 := hbd x2 hx2; have b3 := hbd x3 hx3
  have k1 : x0 + x2 = 2 * x1 := by
    apply oma_cast_inj (p := p) (by omega) (by omega)
    push_cast
    rw [e0, e1, e2]; push_cast; ring
  have k2 : x1 + x3 = 2 * x2 := by
    apply oma_cast_inj (p := p) (by omega) (by omega)
    push_cast
    rw [e1, e2, e3]; push_cast; ring
  have hne : x0 ≠ x1 := by
    rintro rfl
    apply hd
    have : (a + ((0 : ℕ) : ZMod p) * d) = a + ((1 : ℕ) : ZMod p) * d := e0.symm.trans e1
    push_cast at this
    simpa using this
  have m0 : x0 ∈ (S : Set ℕ) := Finset.mem_coe.mpr hx0
  have m1 : x1 ∈ (S : Set ℕ) := Finset.mem_coe.mpr hx1
  have m2 : x2 ∈ (S : Set ℕ) := Finset.mem_coe.mpr hx2
  have m3 : x3 ∈ (S : Set ℕ) := Finset.mem_coe.mpr hx3
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · apply oma_not_free x0 (x1 - x0) (by omega) m0
      (by rw [show x0 + (x1 - x0) = x1 by omega]; exact m1)
      (by rw [show x0 + 2 * (x1 - x0) = x2 by omega]; exact m2)
      (by rw [show x0 + 3 * (x1 - x0) = x3 by omega]; exact m3) hf
  · apply oma_not_free x3 (x0 - x1) (by omega) m3
      (by rw [show x3 + (x0 - x1) = x2 by omega]; exact m2)
      (by rw [show x3 + 2 * (x0 - x1) = x1 by omega]; exact m1)
      (by rw [show x3 + 3 * (x0 - x1) = x0 by omega]; exact m0) hf
