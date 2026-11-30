import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R42.H2.R2.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R42.H2.R2.H1.R1.H1.R1
-- Credit: @lnv-louis

/-! A nonconstant cyclic progression mod `4N` inside `[N, 2N)` is an honest progression. -/

lemma OMA.int_eq_of_zmod_eq {M : ℕ} {u v : ℤ} (h : (u : ZMod M) = (v : ZMod M))
    (hlt : |u - v| < M) : u = v := by
  have hd : (M : ℤ) ∣ u - v := (ZMod.intCast_eq_intCast_iff_dvd_sub v u M).1 h.symm
  have := Int.eq_zero_of_abs_lt_dvd hd hlt
  omega

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1_H1_R1.H2 := by
  intro k N S hk hN hS hlt
  classical
  obtain ⟨p, hmem, hd0⟩ : ∃ p : ℕ × ℕ, p ∈ (S ×ˢ Finset.range (4 * N)).filter
      (fun p : ℕ × ℕ => ∀ i ∈ Finset.range k, (p.1 + i * p.2) % (4 * N) ∈ S) ∧ p.2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply absurd hlt
    push Not
    calc _ ≤ (S.image fun a => (a, 0)).card := by
          apply Finset.card_le_card
          intro p hp
          refine Finset.mem_image.2 ⟨p.1, (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1, ?_⟩
          ext
          · rfl
          · exact (hcon p hp).symm
      _ ≤ S.card := Finset.card_image_le
  obtain ⟨a, d⟩ := p
  obtain ⟨hp, hall⟩ := Finset.mem_filter.1 hmem
  have hdlt : d < 4 * N := Finset.mem_range.1 (Finset.mem_product.1 hp).2
  simp only at hd0 hall
  set b : ℕ → ℕ := fun i => (a + i * d) % (4 * N) with hbdef
  have hb : ∀ i, i < k → b i ∈ S := fun i hi => hall i (Finset.mem_range.2 hi)
  have hbd : ∀ i, i < k → N ≤ b i ∧ b i < 2 * N := fun i hi =>
    Finset.mem_Ico.1 (hS (hb i hi))
  have hcast : ∀ i, ((b i : ℕ) : ZMod (4 * N)) = (a : ZMod (4 * N)) + (i : ZMod (4 * N)) * d := by
    intro i
    simp only [hbdef, ZMod.natCast_mod]
    push_cast
    ring
  set δ : ℤ := (b 1 : ℤ) - b 0 with hδ
  have hstep : ∀ i, i + 1 < k → (b (i + 1) : ℤ) - b i = δ := by
    intro i hi
    have h1 := hbd (i + 1) hi
    have h2 := hbd i (by omega)
    have h3 := hbd 1 (by omega)
    have h4 := hbd 0 (by omega)
    apply OMA.int_eq_of_zmod_eq (M := 4 * N)
    · rw [hδ]
      push_cast
      rw [hcast (i + 1), hcast i, hcast 1, hcast 0]
      push_cast
      ring
    · rw [abs_lt]
      constructor <;> push_cast <;> omega
  have hlin : ∀ i, i < k → (b i : ℤ) = b 0 + i * δ := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have := hstep j hj
      rw [ih (by omega)] at this
      push_cast
      linarith
  have hδ0 : δ ≠ 0 := by
    intro h0
    apply hd0
    have e : b 1 = b 0 := by omega
    have e1 := hcast 1
    have e0 := hcast 0
    rw [e, e0] at e1
    have hz : ((d : ℕ) : ZMod (4 * N)) = 0 := by
      have := e1.symm
      simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero] at this
      exact (add_eq_left).1 this
    rw [ZMod.natCast_eq_zero_iff] at hz
    exact Nat.eq_zero_of_dvd_of_lt hz hdlt
  rcases lt_or_gt_of_ne hδ0 with hneg | hpos
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = -δ := ⟨(-δ).toNat, Int.toNat_of_nonneg (by omega)⟩
    refine ⟨b (k - 1), t, by omega, fun i hi => ?_⟩
    have hj : ((k - 1 - i : ℕ) : ℤ) = (k : ℤ) - 1 - i := by omega
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have e : ((b (k - 1) + i * t : ℕ) : ℤ) = b (k - 1 - i) := by
      push_cast
      rw [ht, hlin (k - 1) (by omega), hlin (k - 1 - i) (by omega), hj, hk1]
      ring
    have e' : b (k - 1) + i * t = b (k - 1 - i) := by exact_mod_cast e
    rw [e']
    exact hb _ (by omega)
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = δ := ⟨δ.toNat, Int.toNat_of_nonneg (by omega)⟩
    refine ⟨b 0, t, by omega, fun i hi => ?_⟩
    have e : ((b 0 + i * t : ℕ) : ℤ) = b i := by
      push_cast
      rw [ht, hlin i hi]
    have e' : b 0 + i * t = b i := by exact_mod_cast e
    rw [e']
    exact hb i hi
