import OMAStatements.S_mo_137320

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_137320.main := by
  intro n hn
  let c : Fin n → ℝ := fun i => 2 * (i : ℝ) + 2
  let p : MvPolynomial (Fin n) ℝ := (∑ i : Fin n, (X i - C (c i)) ^ 2) - 1
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · -- p.totalDegree = 2
    apply le_antisymm
    · have hsum : ∀ s : Finset (Fin n),
          (∑ i ∈ s, (X i - C (c i)) ^ 2).totalDegree ≤ 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine (totalDegree_add _ _).trans (max_le ?_ ih)
          refine (totalDegree_pow _ 2).trans ?_
          have hlin : (X a - C (c a)).totalDegree ≤ 1 := by
            rw [sub_eq_add_neg]
            refine (totalDegree_add _ _).trans (max_le ?_ ?_)
            · simp [totalDegree_X]
            · rw [← C_neg, totalDegree_C]
              omega
          omega
      have hp_eq : p = (∑ i : Fin n, (X i - C (c i)) ^ 2) + C (-1 : ℝ) := by
        simp [p, sub_eq_add_neg]
      rw [hp_eq]
      refine (totalDegree_add _ _).trans (max_le (hsum Finset.univ) ?_)
      simp
    · let i0 : Fin n := ⟨0, by omega⟩
      have hne0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i0 2 := by
        intro h
        have := congr_arg (fun f : Fin n →₀ ℕ => f i0) h
        simp at this
      have hcoeff : p.coeff (Finsupp.single i0 2) = 1 := by
        have hterm : ∀ i : Fin n,
            ((X i - C (c i)) ^ 2).coeff (Finsupp.single i0 2) =
              if i = i0 then (1 : ℝ) else 0 := by
          intro i
          have hexp : (X i - C (c i)) ^ 2 =
              X i ^ 2 + C (-2 * c i) * X i + C (c i ^ 2) := by
            simp only [map_mul, map_neg, map_ofNat, map_pow]
            ring
          rw [hexp, coeff_add, coeff_add, coeff_C_mul]
          have h1 : (X i ^ 2 : MvPolynomial (Fin n) ℝ).coeff (Finsupp.single i0 2) =
              if i = i0 then (1 : ℝ) else 0 := by
            rw [coeff_X_pow]
            by_cases hi : i = i0
            · subst hi; simp
            · simp [hi, Finsupp.single_left_inj (by norm_num : (2 : ℕ) ≠ 0)]
          have h2 : (X i : MvPolynomial (Fin n) ℝ).coeff (Finsupp.single i0 2) = 0 := by
            rw [← pow_one (X i), coeff_X_pow]
            split_ifs with h
            · have := congr_arg (fun f : Fin n →₀ ℕ => f i) h
              simp only [Finsupp.single_eq_same, Finsupp.single_apply] at this
              split_ifs at this <;> omega
            · rfl
          have h3 : (C (c i ^ 2) : MvPolynomial (Fin n) ℝ).coeff (Finsupp.single i0 2) = 0 := by
            rw [coeff_C, if_neg hne0]
          rw [h1, h2, h3]
          ring
        have h1 : (1 : MvPolynomial (Fin n) ℝ).coeff (Finsupp.single i0 2) = 0 := by
          rw [← C_1, coeff_C, if_neg hne0]
        simp only [p, coeff_sub, coeff_sum, hterm, h1, sub_zero]
        simp
      have hsupp : Finsupp.single i0 2 ∈ p.support :=
        mem_support_iff.mpr (by rw [hcoeff]; norm_num)
      have hle := le_totalDegree hsupp
      simpa using hle
  · -- ¬ p.IsSymmetric
    intro hsym
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro h
      have hv := congr_arg Fin.val h
      simp [i0, i1] at hv
    let σ : Equiv.Perm (Fin n) := Equiv.swap i0 i1
    have hren := hsym σ
    let x : Fin n → ℝ := c
    have hev1 : eval x p = -1 := by
      simp [p, x, eval_sub, eval_pow, eval_X, eval_C]
    have hev2 : eval x (rename σ p) = eval (x ∘ σ) p := by
      rw [eval_rename]
    rw [hren, hev1] at hev2
    have hge : 0 ≤ ∑ i ∈ Finset.univ.erase i0, ((x ∘ σ) i - c i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have heval_xσ : eval (x ∘ σ) p =
        ((x ∘ σ) i0 - c i0) ^ 2 +
          (∑ i ∈ Finset.univ.erase i0, ((x ∘ σ) i - c i) ^ 2) - 1 := by
      simp only [p, eval_sub, eval_pow, eval_X, eval_C, map_one, map_sum]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hσ0 : (x ∘ σ) i0 = c i1 := by
      simp [x, σ, Equiv.swap_apply_left]
    have hc_diff : ((x ∘ σ) i0 - c i0) ^ 2 = 4 := by
      rw [hσ0]
      simp [c, i0, i1]
      norm_num
    linarith
  · -- ∀ x, (∀ i, 0 ≤ x i) → (Finset.univ.image x).card < n → 0 ≤ eval x p
    intro x _ hcard
    have hnotinj : ¬ Function.Injective x := by
      intro hinj
      have hc := Finset.card_image_of_injective Finset.univ hinj
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      omega
    simp only [Function.Injective, not_forall] at hnotinj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
    let f : Fin n → ℝ := fun k => (x k - c k) ^ 2
    have hev : eval x p = (∑ k : Fin n, f k) - 1 := by
      simp [p, f, eval_sub, eval_pow, eval_X, eval_C]
    have hsplit : ∑ k : Fin n, f k =
        f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
      rw [← Finset.add_sum_erase (Finset.univ.erase i) f
        (Finset.mem_erase.mpr ⟨Ne.symm hij_ne, Finset.mem_univ j⟩)]
      ring
    have hrest : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, f k :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hdiff_nat : (i : ℕ) ≠ (j : ℕ) := fun h => hij_ne (Fin.ext h)
    have hsq_ij : 1 ≤ ((i : ℝ) - (j : ℝ)) ^ 2 := by
      rcases lt_or_gt_of_ne hdiff_nat with hlt | hgt
      · have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        nlinarith
      · have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
        nlinarith
    have hfij : 2 ≤ f i + f j := by
      simp only [f, hij_eq, c]
      have hident :
          (x j - (2 * (i : ℝ) + 2)) ^ 2 + (x j - (2 * (j : ℝ) + 2)) ^ 2 =
            2 * (x j - ((i : ℝ) + (j : ℝ) + 2)) ^ 2 + 2 * ((i : ℝ) - (j : ℝ)) ^ 2 := by
        ring
      rw [hident]
      nlinarith [sq_nonneg (x j - ((i : ℝ) + (j : ℝ) + 2))]
    linarith
  · -- ∃ x, (∀ i, 0 < x i) ∧ eval x p < 0
    refine ⟨c, ?_, ?_⟩
    · intro i
      simp only [c]
      positivity
    · simp [p, eval_sub, eval_pow, eval_X, eval_C]
