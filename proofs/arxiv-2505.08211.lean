import OMAStatements.S_arxiv_2505_08211

open OMA.S_arxiv_2505_08211

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_08211.main := by
  intro k i j hi hik hj hjk hij M z I hI h
  unfold minor
  set J := firstIndices k i
  set rowEmb := I.orderEmbOfFin rfl
  set colEmb := J.orderEmbOfFin h
  have hcol_mem : ∀ x : Fin I.card, colEmb x ∈ J := fun x => Finset.orderEmbOfFin_mem J h x
  have hcol_lt : ∀ x : Fin I.card, (colEmb x).val < i := by
    intro x
    have hx := hcol_mem x
    simpa [J, firstIndices] using hx
  have hrange : Set.range colEmb = (J : Set (Fin k)) := Finset.range_orderEmbOfFin J h
  rcases lt_or_gt_of_ne hij with hilt | hjlt
  · have hsub : (M * braidMatrix k j z).submatrix rowEmb colEmb = M.submatrix rowEmb colEmb := by
      ext p q
      simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      have hq : (colEmb q).val < i := hcol_lt q
      have hB : ∀ r : Fin k, braidMatrix k j z r (colEmb q) =
          (1 : Matrix (Fin k) (Fin k) ℂ) r (colEmb q) := by
        intro r
        unfold braidMatrix
        have h1 : (colEmb q).val + 1 ≠ j := by omega
        have h2 : (colEmb q).val ≠ j := by omega
        simp [h1, h2]
      simp [hB, Matrix.one_apply]
    rw [hsub]
  · set B_sub : Matrix (Fin I.card) (Fin I.card) ℂ :=
      (braidMatrix k j z).submatrix colEmb colEmb
    have hsub : (M * braidMatrix k j z).submatrix rowEmb colEmb =
        M.submatrix rowEmb colEmb * B_sub := by
      ext p q
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, B_sub]
      have hmap : Finset.univ.map colEmb.toEmbedding = J := by
        ext r
        simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
        change r ∈ Set.range colEmb ↔ r ∈ (J : Set (Fin k))
        rw [hrange]
      have hsum_map : ∑ r ∈ J, M (rowEmb p) r * braidMatrix k j z r (colEmb q) =
          ∑ x : Fin I.card, M (rowEmb p) (colEmb x) * braidMatrix k j z (colEmb x) (colEmb q) := by
        rw [← hmap, Finset.sum_map]
        rfl
      rw [← hsum_map]
      symm
      apply Finset.sum_subset (Finset.subset_univ J)
      intro r _ hrJ
      have hrge : i ≤ r.val := by
        by_contra hlt
        exact hrJ (by simpa [J, firstIndices] using Nat.lt_of_not_ge hlt)
      have hq : (colEmb q).val < i := hcol_lt q
      have hneq : r ≠ colEmb q := fun heq => by
        have := congrArg Fin.val heq
        omega
      have hB0 : braidMatrix k j z r (colEmb q) = 0 := by
        unfold braidMatrix
        have h1 : r.val + 1 ≠ j := by omega
        have h2 : r.val ≠ j := by omega
        simp [h1, h2, Matrix.one_apply, hneq]
      simp [hB0]
    rw [hsub, Matrix.det_mul]
    have hdet : B_sub.det = 1 := by
      have ha0_lt : j - 1 < k := by omega
      have hb0_lt : j < k := by omega
      set a0 : Fin k := ⟨j - 1, ha0_lt⟩
      set b0 : Fin k := ⟨j, hb0_lt⟩
      have ha0J : a0 ∈ J := by
        simp only [J, firstIndices, Finset.mem_filter, Finset.mem_univ, true_and, a0]
        omega
      have hb0J : b0 ∈ J := by
        simp only [J, firstIndices, Finset.mem_filter, Finset.mem_univ, true_and, b0]
        omega
      have ha_ex : ∃ a : Fin I.card, colEmb a = a0 := by
        change a0 ∈ Set.range colEmb
        rw [hrange]
        exact ha0J
      have hb_ex : ∃ b : Fin I.card, colEmb b = b0 := by
        change b0 ∈ Set.range colEmb
        rw [hrange]
        exact hb0J
      rcases ha_ex with ⟨a, ha⟩
      rcases hb_ex with ⟨b, hb⟩
      have hab : a ≠ b := by
        intro heq
        have h1 := congrArg (fun x => (colEmb x).val) heq
        rw [ha, hb] at h1
        simp only [a0, b0] at h1
        omega
      have hval_a : (colEmb a).val + 1 = j := by rw [ha]; simp only [a0]; omega
      have hval_b : (colEmb b).val = j := by rw [hb]
      have hcol_ne_a : ∀ x : Fin I.card, x ≠ a → (colEmb x).val + 1 ≠ j := by
        intro x hx heq
        apply hx
        apply colEmb.injective
        apply Fin.ext
        rw [ha]
        simp only [a0]
        omega
      have hcol_ne_b : ∀ x : Fin I.card, x ≠ b → (colEmb x).val ≠ j := by
        intro x hx heq
        apply hx
        apply colEmb.injective
        apply Fin.ext
        rw [hb]
        exact heq
      have hB_other : ∀ x y : Fin I.card, y ≠ a → y ≠ b → B_sub x y = if x = y then 1 else 0 := by
        intro x y hya hyb
        simp only [B_sub, Matrix.submatrix_apply, braidMatrix]
        have h1 := hcol_ne_a y hya
        have h2 := hcol_ne_b y hyb
        simp [h1, h2, Matrix.one_apply, colEmb.injective.eq_iff]
      have hB_ab : B_sub a b = -1 := by
        simp only [B_sub, Matrix.submatrix_apply, braidMatrix]
        have hne : (colEmb b).val + 1 ≠ j := by omega
        simp [hval_a, hval_b, hne]
      have hB_ba : B_sub b a = 1 := by
        simp only [B_sub, Matrix.submatrix_apply, braidMatrix]
        have hne1 : (colEmb b).val + 1 ≠ j := by omega
        have hne2 : (colEmb a).val ≠ j := by omega
        simp [hval_a, hval_b, hne1, hne2]
      have hB_xb : ∀ x : Fin I.card, x ≠ a → B_sub x b = 0 := by
        intro x hxa
        simp only [B_sub, Matrix.submatrix_apply, braidMatrix]
        have h1 := hcol_ne_a x hxa
        have hne : (colEmb b).val + 1 ≠ j := by omega
        by_cases hxb : x = b
        · subst hxb
          simp [h1, hval_b, hne]
        · have h2 := hcol_ne_b x hxb
          simp [h1, h2, hval_b, hne, Matrix.one_apply, colEmb.injective.eq_iff, hxb]
      rw [Matrix.det_apply]
      rw [Finset.sum_eq_single (Equiv.swap a b)]
      · rw [Equiv.Perm.sign_swap hab]
        have hprod : ∏ x : Fin I.card, B_sub (Equiv.swap a b x) x = -1 := by
          have hsub_prod : ∏ x : Fin I.card, B_sub (Equiv.swap a b x) x =
              ∏ x ∈ ({a, b} : Finset (Fin I.card)), B_sub (Equiv.swap a b x) x := by
            symm
            apply Finset.prod_subset (Finset.subset_univ _)
            intro x _ hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            rw [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2, hB_other x x hx.1 hx.2, if_pos rfl]
          rw [hsub_prod, Finset.prod_pair hab, Equiv.swap_apply_left, Equiv.swap_apply_right,
            hB_ba, hB_ab]
          ring
        rw [hprod]
        simp
      · intro σ _ hσ
        suffices h0 : ∏ x : Fin I.card, B_sub (σ x) x = 0 by rw [h0, smul_zero]
        by_contra hne
        have hall : ∀ x : Fin I.card, B_sub (σ x) x ≠ 0 := by
          intro x
          exact Finset.prod_ne_zero_iff.mp hne x (Finset.mem_univ x)
        have hfix : ∀ x : Fin I.card, x ≠ a → x ≠ b → σ x = x := by
          intro x hxa hxb
          have hx := hall x
          rw [hB_other (σ x) x hxa hxb] at hx
          by_contra hne'
          simp [hne'] at hx
        have hσb : σ b = a := by
          by_contra hne'
          exact hall b (hB_xb (σ b) hne')
        have hσa : σ a = b := by
          by_contra hne_b
          by_cases hne_a : σ a = a
          · exact hab (σ.injective (hne_a.trans hσb.symm))
          · have hfix_sa := hfix (σ a) hne_a hne_b
            exact hne_a (σ.injective hfix_sa)
        apply hσ
        ext x
        by_cases hxa : x = a
        · subst hxa; rw [hσa, Equiv.swap_apply_left]
        · by_cases hxb : x = b
          · subst hxb; rw [hσb, Equiv.swap_apply_right]
          · rw [hfix x hxa hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hdet, mul_one]
