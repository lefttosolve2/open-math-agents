import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R2_H2_R1

theorem L1 : ∀ (S : Finset ℕ), (S : Set ℕ).IsAPOfLengthFree 4 → ∀ a e : ℕ, 0 < e → a ∈ S → a + e ∈ S → a + 2 * e ∈ S → a + 3 * e ∈ S → False := by
  intro S hfree a e he ha h1 h2 h3
  have hinj : Function.Injective (fun n : ℕ => a + n * e) := by
    intro m n hmn
    have h' : a + m * e = a + n * e := hmn
    exact Nat.eq_of_mul_eq_mul_right he (Nat.add_left_cancel h')
  have hTS : (((Finset.range 4).image (fun n : ℕ => a + n * e) : Finset ℕ) : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    rw [Finset.mem_range] at hn
    interval_cases n
    · simpa using ha
    · simpa using h1
    · simpa using h2
    · simpa using h3
  refine absurd (hfree _ hTS ⟨a, e, ?_, ?_⟩) (by norm_num)
  · first
      | rw [ENat.card_coe_set_eq]
      | change Set.encard _ = _
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj, Finset.card_range]
    all_goals norm_num
  · ext x
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      Set.mem_setOf_eq, smul_eq_mul, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩

theorem L2 : ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N → (∀ x : ℕ, x ∈ S → x + 1 ∈ S → x + 2 ∈ S → x + 3 ∈ S → False) → 4 * S.card ≤ 3 * (N + 3) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S hS hfree
  by_cases hN : N < 4
  · have h1 : S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS
    rw [Nat.card_Icc] at h1
    omega
  · push_neg at hN
    have hU : S ⊆ S.filter (fun x => x ≤ N - 4) ∪ S.filter (fun x => ¬ x ≤ N - 4) := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h : x ≤ N - 4
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    have hsplit : S.card ≤ (S.filter (fun x => x ≤ N - 4)).card + (S.filter (fun x => ¬ x ≤ N - 4)).card :=
      (Finset.card_le_card hU).trans (Finset.card_union_le _ _)
    have hA : S.filter (fun x => x ≤ N - 4) ⊆ Finset.Icc 1 (N - 4) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hx1, hx2⟩ := hx
      have h := hS hx1
      rw [Finset.mem_Icc] at h ⊢
      omega
    have hIH := ih (N - 4) (by omega) (S.filter (fun x => x ≤ N - 4)) hA
      (fun x h0 h1 h2 h3 => hfree x (Finset.mem_filter.mp h0).1 (Finset.mem_filter.mp h1).1
        (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h3).1)
    have hB : (S.filter (fun x => ¬ x ≤ N - 4)).card ≤ 3 := by
      have hy : ∃ y, N - 3 ≤ y ∧ y ≤ N ∧ y ∉ S := by
        by_contra hc
        push_neg at hc
        exact hfree (N - 3) (hc _ le_rfl (by omega)) (hc _ (by omega) (by omega))
          (hc _ (by omega) (by omega)) (hc _ (by omega) (by omega))
      obtain ⟨y, hy1, hy2, hy3⟩ := hy
      have hsub : S.filter (fun x => ¬ x ≤ N - 4) ⊆ (Finset.Icc (N - 3) N).erase y := by
        intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨hx1, hx2⟩ := hx
        have h := hS hx1
        rw [Finset.mem_Icc] at h
        rw [Finset.mem_erase, Finset.mem_Icc]
        refine ⟨?_, by omega, by omega⟩
        intro hxy
        subst hxy
        exact hy3 hx1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by rw [Finset.mem_Icc]; omega), Nat.card_Icc] at hc
      omega
    omega

theorem L3 : ∀ N : ℕ, 1 ≤ N → ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N := by
  intro N hN
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  exact ⟨p, hp, h1, by omega⟩

theorem L4 : ∀ p x y : ℕ, x < p → y < p → (x : ZMod p) = (y : ZMod p) → x = y := by
  intro p x y hx hy h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

theorem L5 : ∀ (N p : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N → N < p → (S.image (fun x : ℕ => (x : ZMod p))).card = S.card := by
  intro N p S hS hp
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hx' := (Finset.mem_Icc.mp (hS (Finset.mem_coe.mp hx))).2
  have hy' := (Finset.mem_Icc.mp (hS (Finset.mem_coe.mp hy))).2
  exact L4 p x y (by omega) (by omega) hxy

theorem L6 : ∀ (N p : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N → 2 * N < p → (∀ a e : ℕ, 0 < e → a ∈ S → a + e ∈ S → a + 2 * e ∈ S → a + 3 * e ∈ S → False) → ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  intro N p S hS hp hfree
  rintro ⟨a, d, hd, h⟩
  obtain ⟨x0, hx0S, hx0⟩ := Finset.mem_image.mp (h 0 (by norm_num))
  obtain ⟨x1, hx1S, hx1⟩ := Finset.mem_image.mp (h 1 (by norm_num))
  obtain ⟨x2, hx2S, hx2⟩ := Finset.mem_image.mp (h 2 (by norm_num))
  obtain ⟨x3, hx3S, hx3⟩ := Finset.mem_image.mp (h 3 (by norm_num))
  have e0 : (x0 : ZMod p) = a := by
    calc (x0 : ZMod p) = a + ((0 : ℕ) : ZMod p) * d := hx0
      _ = a := by simp
  have e1 : (x1 : ZMod p) = a + d := by
    calc (x1 : ZMod p) = a + ((1 : ℕ) : ZMod p) * d := hx1
      _ = a + d := by simp
  have e2 : (x2 : ZMod p) = a + 2 * d := by
    calc (x2 : ZMod p) = a + ((2 : ℕ) : ZMod p) * d := hx2
      _ = a + 2 * d := by push_cast; ring
  have e3 : (x3 : ZMod p) = a + 3 * d := by
    calc (x3 : ZMod p) = a + ((3 : ℕ) : ZMod p) * d := hx3
      _ = a + 3 * d := by push_cast; ring
  have b0 := Finset.mem_Icc.mp (hS hx0S)
  have b1 := Finset.mem_Icc.mp (hS hx1S)
  have b2 := Finset.mem_Icc.mp (hS hx2S)
  have b3 := Finset.mem_Icc.mp (hS hx3S)
  have k1 : x0 + x2 = 2 * x1 := by
    refine L4 p _ _ (by omega) (by omega) ?_
    push_cast
    rw [e0, e1, e2]
    ring
  have k2 : x1 + x3 = 2 * x2 := by
    refine L4 p _ _ (by omega) (by omega) ?_
    push_cast
    rw [e1, e2, e3]
    ring
  have hne : x0 ≠ x1 := by
    intro heq
    apply hd
    have hc : (x0 : ZMod p) = (x1 : ZMod p) := by rw [heq]
    rw [e0, e1] at hc
    linear_combination -hc
  by_cases hlt : x0 < x1
  · exact hfree x0 (x1 - x0) (by omega) hx0S
      (by rw [show x0 + (x1 - x0) = x1 by omega]; exact hx1S)
      (by rw [show x0 + 2 * (x1 - x0) = x2 by omega]; exact hx2S)
      (by rw [show x0 + 3 * (x1 - x0) = x3 by omega]; exact hx3S)
  · exact hfree x3 (x0 - x1) (by omega) hx3S
      (by rw [show x3 + (x0 - x1) = x2 by omega]; exact hx2S)
      (by rw [show x3 + 2 * (x0 - x1) = x1 by omega]; exact hx1S)
      (by rw [show x3 + 3 * (x0 - x1) = x0 by omega]; exact hx0S)

theorem L7 : ∀ N : ℕ, 2 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree 4 → 4 * S.card ≤ 3 * (N + 3) ∧ ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧ (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧ ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  intro N hN S hS hfree
  have hno := L1 S hfree
  refine ⟨L2 N S hS (fun x h0 h1 h2 h3 => hno x 1 Nat.one_pos h0 h1 (by simpa using h2) (by simpa using h3)), ?_⟩
  obtain ⟨p, hp, h1, h2⟩ := L3 N (by omega)
  exact ⟨p, hp, h1, h2, L5 N p S hS (by omega), L6 N p S hS h1 hno⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R2_H2_R1.H1 := by
  intro N hN S hS hfree
  exact L7 N hN S hS hfree
