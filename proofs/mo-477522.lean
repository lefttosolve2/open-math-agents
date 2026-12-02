import OMAStatements.S_mo_477522

open Polynomial
open scoped BigOperators Polynomial

private lemma coeff_pos_of_prod_X_sub_neg (r : Multiset ℝ) (hr : ∀ x ∈ r, x < 0) :
    ∀ k ≤ r.card, 0 < ((r.map fun x => X - C x).prod).coeff k := by
  induction r using Multiset.induction_on with
  | empty =>
    intro k hk
    simp only [Multiset.card_zero, Nat.le_zero] at hk
    subst hk
    simp
  | cons a s ih =>
    intro k hk
    have ha : a < 0 := hr a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, x < 0 := fun x hx => hr x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons]
    cases k with
    | zero =>
      rw [coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_X, eval_C, zero_sub,
        ← coeff_zero_eq_eval_zero]
      have h0 : 0 < ((s.map fun x => X - C x).prod).coeff 0 := ih hs 0 (Nat.zero_le _)
      nlinarith
    | succ m =>
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      simp only [Multiset.card_cons] at hk
      have hdeg_s : ((s.map fun x => X - C x).prod).natDegree ≤ s.card := by
        calc ((s.map fun x => X - C x).prod).natDegree
            ≤ ((s.map fun x => X - C x).map natDegree).sum := natDegree_multiset_prod_le _
          _ = s.card := by
              have : (s.map fun x => X - C x).map natDegree = Multiset.replicate s.card 1 := by
                rw [Multiset.map_map]
                calc s.map (natDegree ∘ fun x => X - C x)
                    = s.map (fun _ => 1) := Multiset.map_congr rfl fun x _ => natDegree_X_sub_C x
                  _ = Multiset.replicate s.card 1 := Multiset.map_const' s 1
              rw [this, Multiset.sum_replicate, smul_eq_mul, mul_one]
      have h1 : 0 < ((s.map fun x => X - C x).prod).coeff m := ih hs m (by omega)
      have h2 : 0 ≤ ((s.map fun x => X - C x).prod).coeff (m + 1) := by
        by_cases hle : m + 1 ≤ s.card
        · exact (ih hs (m + 1) hle).le
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_477522.main := by
  classical
  intro n a ha _
  -- Bijection between intervals n a and options n a via (i, j) ↦ Finset.Icc i j
  refine (Finset.card_bij (fun (ij : ℕ × ℕ) _ => Finset.Icc ij.1 ij.2) ?_ ?_ ?_).symm
  · -- Maps intervals n a into options n a
    intro ij hij
    unfold OMA.S_mo_477522.intervals at hij
    unfold OMA.S_mo_477522.options
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_powerset] at hij ⊢
    refine ⟨?_, Finset.nonempty_Icc.mpr hij.2.1, hij.2.2⟩
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · -- Injective on intervals n a
    intro ij₁ hij₁ ij₂ hij₂ heq
    unfold OMA.S_mo_477522.intervals at hij₁ hij₂
    simp only [Finset.mem_filter] at hij₁ hij₂
    have hne1 : (Finset.Icc ij₁.1 ij₁.2).Nonempty := Finset.nonempty_Icc.mpr hij₁.2.1
    have hmin1 : (Finset.Icc ij₁.1 ij₁.2).min' hne1 = ij₁.1 := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.left_mem_Icc.mpr hij₁.2.1)
      · exact Finset.le_min' _ _ _ fun x hx => (Finset.mem_Icc.mp hx).1
    have hmin2 : (Finset.Icc ij₂.1 ij₂.2).min' (heq ▸ hne1) = ij₂.1 := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.left_mem_Icc.mpr hij₂.2.1)
      · exact Finset.le_min' _ _ _ fun x hx => (Finset.mem_Icc.mp hx).1
    have hmax1 : (Finset.Icc ij₁.1 ij₁.2).max' hne1 = ij₁.2 := by
      apply le_antisymm
      · exact Finset.max'_le _ _ _ fun x hx => (Finset.mem_Icc.mp hx).2
      · exact Finset.le_max' _ _ (Finset.right_mem_Icc.mpr hij₁.2.1)
    have hmax2 : (Finset.Icc ij₂.1 ij₂.2).max' (heq ▸ hne1) = ij₂.2 := by
      apply le_antisymm
      · exact Finset.max'_le _ _ _ fun x hx => (Finset.mem_Icc.mp hx).2
      · exact Finset.le_max' _ _ (Finset.right_mem_Icc.mpr hij₂.2.1)
    ext
    · rw [← hmin1, ← hmin2]; congr 1
    · rw [← hmax1, ← hmax2]; congr 1
  · -- Surjective: every s ∈ options n a is Finset.Icc (s.min' hs) (s.max' hs)!
    intro s hs
    unfold OMA.S_mo_477522.options at hs
    simp only [Finset.mem_filter, Finset.mem_powerset] at hs
    rcases hs with ⟨hsub, hne, hsplits⟩
    let i := s.min' hne
    let j := s.max' hne
    have hij : i ≤ j := Finset.min'_le _ _ (Finset.max'_mem s hne)
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hsub (Finset.max'_mem s hne)))
    have hi_le : i ≤ n := le_trans hij hj_le
    -- Define Q = ∑ m ∈ s, C (a m) * X^(m - i), so chosen a s = X^i * Q
    let Q : ℝ[X] := ∑ m ∈ s, C (a m) * X ^ (m - i)
    have hP_eq : OMA.S_mo_477522.chosen a s = X ^ i * Q := by
      unfold OMA.S_mo_477522.chosen
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmi : i ≤ m := Finset.min'_le s m hm
      rw [← mul_assoc, mul_comm (X ^ i) (C (a m)), mul_assoc, ← pow_add, Nat.add_sub_cancel' hmi]
    have hQ_coeff : ∀ k : ℕ, Q.coeff k = if k + i ∈ s then a (k + i) else 0 := by
      intro k
      dsimp [Q]
      rw [finset_sum_coeff]
      simp_rw [coeff_C_mul, coeff_X_pow]
      by_cases hk : k + i ∈ s
      · rw [if_pos hk, Finset.sum_eq_single (k + i)]
        · simp
        · intro m hm hne_m
          have hmi : i ≤ m := Finset.min'_le s m hm
          have : k ≠ m - i := by omega
          simp [this]
        · intro h; exact absurd hk h
      · rw [if_neg hk]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmi : i ≤ m := Finset.min'_le s m hm
        have hne_m : m ≠ k + i := fun h => hk (h ▸ hm)
        have : k ≠ m - i := by omega
        simp [this]
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have := congrArg (fun p : ℝ[X] => p.coeff 0) h0
      rw [hQ_coeff 0, zero_add, if_pos (Finset.min'_mem s hne), coeff_zero] at this
      exact (ha i hi_le).ne' this
    have hQ_deg : Q.natDegree = j - i := by
      apply le_antisymm
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro k hk
        rw [hQ_coeff k]
        split_ifs with hmem
        · have : k + i ≤ j := Finset.le_max' s (k + i) hmem
          omega
        · rfl
      · apply le_natDegree_of_ne_zero
        rw [hQ_coeff (j - i), Nat.sub_add_cancel hij, if_pos (Finset.max'_mem s hne)]
        exact (ha j hj_le).ne'
    have hQ_lc : 0 < Q.leadingCoeff := by
      rw [leadingCoeff, hQ_deg, hQ_coeff (j - i), Nat.sub_add_cancel hij, if_pos (Finset.max'_mem s hne)]
      exact ha j hj_le
    -- Since chosen a s = X^i * Q splits over ℝ, Q splits over ℝ
    have hQ_splits : Q.Splits := by
      rw [hP_eq] at hsplits
      exact (splits_mul_iff (pow_ne_zero i X_ne_zero) hQ_ne).mp hsplits |>.2
    -- Every root of Q is strictly negative (since Q(x) ≥ a i > 0 for all x ≥ 0)
    have hQ_roots_neg : ∀ x ∈ Q.roots, x < 0 := by
      intro x hx
      have hroot : Q.eval x = 0 := (mem_roots hQ_ne).mp hx
      by_contra hnn
      push Not at hnn
      have heval : Q.eval x = ∑ m ∈ s, a m * x ^ (m - i) := by
        dsimp [Q]; simp [eval_finset_sum]
      have hterm_nn : ∀ m ∈ s, 0 ≤ a m * x ^ (m - i) := fun m hm => by
        have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hsub hm))
        exact mul_nonneg (ha m hm_le).le (pow_nonneg hnn _)
      have hge : a i ≤ Q.eval x := by
        rw [heval]
        have hsingle : a i * x ^ (i - i) ≤ ∑ m ∈ s, a m * x ^ (m - i) :=
          Finset.single_le_sum (f := fun m => a m * x ^ (m - i)) hterm_nn (Finset.min'_mem s hne)
        simpa [Nat.sub_self] using hsingle
      linarith [ha i hi_le]
    -- Write Q = C Q.leadingCoeff * (Q.roots.map (fun r => X - C r)).prod
    have hQ_prod := hQ_splits.eq_prod_roots
    have hroots_card : Q.roots.card = j - i := by
      rw [← hQ_deg]
      exact (Splits.natDegree_eq_card_roots hQ_splits).symm
    -- Hence every coefficient of Q of degree k ≤ j - i is strictly positive!
    have hs_eq : Finset.Icc i j = s := by
      ext m
      constructor
      · intro hm
        rw [Finset.mem_Icc] at hm
        have hpos : 0 < Q.coeff (m - i) := by
          rw [hQ_prod, coeff_C_mul]
          have h1 := coeff_pos_of_prod_X_sub_neg Q.roots hQ_roots_neg (m - i) (by omega)
          exact mul_pos hQ_lc h1
        rw [hQ_coeff (m - i), Nat.sub_add_cancel hm.1] at hpos
        by_contra hnot
        rw [if_neg hnot] at hpos
        linarith
      · intro hm
        rw [Finset.mem_Icc]
        exact ⟨Finset.min'_le s m hm, Finset.le_max' s m hm⟩
    refine ⟨(i, j), ?_, hs_eq⟩
    unfold OMA.S_mo_477522.intervals
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hij, hs_eq.symm ▸ hsplits⟩
