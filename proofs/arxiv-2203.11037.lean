import OMAStatements.S_arxiv_2203_11037

open OMA.S_arxiv_2203_11037

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11037.main := by
  intro w Z hw h11 hoff hrec
  -- positivity
  have key : ∀ s, ∀ n m, n + m = s → 0 ≤ Z n m ∧ (1 ≤ m → m ≤ n → 0 < Z n m) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro n m hs
      by_cases hoct : 1 ≤ m ∧ m ≤ n
      · have hpos : 0 < Z n m := by
          by_cases h1 : (n, m) = (1, 1)
          · simp only [Prod.mk.injEq] at h1
            rw [h1.1, h1.2]; exact h11
          · rw [hrec n m hoct.1 hoct.2 h1]
            have hA := ih (n - 1 + m) (by omega) (n - 1) m rfl
            have hB := ih (n + (m - 1)) (by omega) n (m - 1) rfl
            have : 0 < Z (n - 1) m + Z n (m - 1) := by
              by_cases hc : m ≤ n - 1
              · have := hA.2 hoct.1 hc
                linarith [hB.1]
              · have h1' : ¬ (n = 1 ∧ m = 1) := fun h => h1 (by rw [h.1, h.2])
                have := hB.2 (by omega) (by omega)
                linarith [hA.1]
            exact mul_pos (hw n m) this
        exact ⟨hpos.le, fun _ _ => hpos⟩
      · rw [hoff n m hoct]
        exact ⟨le_refl _, fun h1 h2 => absurd ⟨h1, h2⟩ hoct⟩
  have pos : ∀ n m, 1 ≤ m → m ≤ n → 0 < Z n m := fun n m h1 h2 => (key _ n m rfl).2 h1 h2
  refine ⟨pos, ?_, ?_⟩
  · intro n m hm hmn
    have p1 := pos (n - 1) m (by omega) (by omega)
    have p2 := pos n (m - 1) (by omega) (by omega)
    have p3 := pos (n - 1) (m - 1) (by omega) (by omega)
    have hr := hrec n m (by omega) (by omega) (by intro h; simp only [Prod.mk.injEq] at h; omega)
    simp only [U, V]
    have e1 : n - 1 - 1 = n - 2 := by omega
    constructor
    · rw [hr]; field_simp
    · rw [hr]; field_simp; ring
  · -- two-row formula
    have z1 : ∀ n, 1 ≤ n → Z n 1 = Z 1 1 * ∏ i ∈ Finset.Icc 2 n, w i 1 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [hrec (n + 1) 1 le_rfl (by omega) (by intro h; simp only [Prod.mk.injEq] at h; omega)]
        rw [hoff (n + 1) 0 (by omega), Nat.add_sub_cancel, ih, add_zero,
          Finset.prod_Icc_succ_top (by omega)]
        ring
    have z2 : ∀ k : ℕ, Z (2 + k) 2 = Z 1 1 * w 2 1 * ∑ l ∈ Finset.Icc 2 (k + 2),
          (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2), w j 2 := by
      intro k
      induction k with
      | zero =>
        rw [hrec 2 2 (by omega) le_rfl (by intro h; simp only [Prod.mk.injEq] at h; omega)]
        rw [hoff 1 2 (by omega), z1 2 (by omega)]
        simp
        ring
      | succ k ih =>
        rw [hrec (2 + (k + 1)) 2 (by omega) (by omega)
          (by intro h; simp only [Prod.mk.injEq] at h; omega)]
        rw [show 2 + (k + 1) - 1 = 2 + k by omega, ih, show (2 : ℕ) - 1 = 1 by rfl,
          z1 (2 + (k + 1)) (by omega)]
        have hsum : ∑ l ∈ Finset.Icc 2 (k + 1 + 2),
            (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 1 + 2), w j 2 =
            (∑ l ∈ Finset.Icc 2 (k + 2),
              (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2), w j 2) * w (k + 3) 2 +
            (∏ i ∈ Finset.Icc 3 (k + 3), w i 1) * w (k + 3) 2 := by
          rw [show k + 1 + 2 = (k + 2) + 1 by ring, Finset.sum_Icc_succ_top (by omega),
            Finset.sum_mul]
          congr 1
          · apply Finset.sum_congr rfl
            intro l hl
            rw [Finset.mem_Icc] at hl
            rw [Finset.prod_Icc_succ_top (by omega)]
            ring
          · rw [Finset.Icc_self, Finset.prod_singleton]
        have h2n : ∏ i ∈ Finset.Icc 2 (2 + (k + 1)), w i 1 =
            w 2 1 * ∏ i ∈ Finset.Icc 3 (k + 3), w i 1 := by
          rw [show 2 + (k + 1) = k + 3 by ring]
          rw [← Finset.mul_prod_Ioc_eq_prod_Icc (by omega)]
          rfl
        rw [hsum, h2n, show 2 + (k + 1) = k + 3 by ring]
        ring
    intro k
    have hw22 := hw 2 2
    have hw21 := hw 2 1
    rw [z2 k, show (2:ℕ) = 2 + 0 by rfl, z2 0]
    simp
    field_simp
