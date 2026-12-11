import OMAStatements.S_mo_345230

open OMA.S_mo_345230

theorem OMA.solution : type_of% @OMA.S_mo_345230.main := by
  intro K R _ _ _ n X hX χ ε hε
  classical
  have hscale : ∀ (a : Kˣ) (x : Fin (n + 1) → K) (i : Fin (n + 1)),
      extendedChar (χ i) (ε i) (((a : K) • x) i) = χ i (a : K) * extendedChar (χ i) (ε i) (x i) := by
    intro a x i
    simp only [Pi.smul_apply, smul_eq_mul, extendedChar]
    by_cases hxi : x i = 0
    · simp only [hxi, mul_zero, ↓reduceIte]
      by_cases hχ : χ i = 1
      · rw [hχ, MulChar.one_apply a.isUnit, one_mul]
      · rw [hε i hχ, mul_zero]
    · have hne : (a : K) * x i ≠ 0 := mul_ne_zero a.ne_zero hxi
      simp only [hxi, hne, ↓reduceIte, map_mul]
  have hprod_scale : ∀ (a : Kˣ) (x : Fin (n + 1) → K),
      (∏ i, extendedChar (χ i) (ε i) (((a : K) • x) i)) =
        (∏ i, χ i (a : K)) * (∏ i, extendedChar (χ i) (ε i) (x i)) := by
    intro a x
    simp_rw [hscale, Finset.prod_mul_distrib]
  have hsplit : (∑ x ∈ X, ∏ i, extendedChar (χ i) (ε i) (x i)) =
      (if 0 ∈ X then ∏ i, ε i else 0) +
        (∑ x ∈ X.erase 0, ∏ i, extendedChar (χ i) (ε i) (x i)) := by
    by_cases h0 : 0 ∈ X
    · rw [if_pos h0, ← Finset.add_sum_erase _ _ h0]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp [extendedChar]
    · rw [if_neg h0, zero_add, Finset.erase_eq_of_notMem h0]
  rw [hsplit]
  apply congrArg₂ (· + ·) (by split_ifs <;> rfl)
  have hbij : (∑ x ∈ X.erase 0, ∏ i, extendedChar (χ i) (ε i) (x i)) =
      ∑ p ∈ X.filter normalized, ∑ a : Kˣ, ∏ i, extendedChar (χ i) (ε i) (((a : K) • p) i) := by
    rw [Finset.sum_comm, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun (ap : Kˣ × (Fin (n + 1) → K)) _ => (ap.1 : K) • ap.2) ?_ ?_ ?_ ?_
    · rintro ⟨a, p⟩ hap
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hap
      refine Finset.mem_erase.mpr ⟨?_, hX a p hap.1⟩
      obtain ⟨j, hj1, _⟩ := hap.2
      intro h0
      have := congrFun h0 j
      simp [hj1] at this
    · rintro ⟨a1, p1⟩ h1 ⟨a2, p2⟩ h2 heq
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at h1 h2
      obtain ⟨j1, hj1_eq, hj1_lt⟩ := h1.2
      obtain ⟨j2, hj2_eq, hj2_lt⟩ := h2.2
      have hj : j1 = j2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := congrFun heq j1
          simp [hj1_eq, hj2_lt j1 hlt] at this
        · have := congrFun heq j2
          simp [hj2_eq, hj1_lt j2 hgt] at this
          exact a2.ne_zero this.symm
      subst hj
      have ha : a1 = a2 := by
        apply Units.ext
        have := congrFun heq j1
        simpa [hj1_eq, hj2_eq] using this
      subst ha
      have hp : p1 = p2 := by
        funext i
        have := congrFun heq i
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact mul_left_cancel₀ a1.ne_zero this
      subst hp
      rfl
    · intro x hx
      rw [Finset.mem_erase] at hx
      have hex : ∃ j : Fin (n + 1), x j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx.1 (funext hall)
      have hne_filt : (Finset.univ.filter (fun j => x j ≠ 0)).Nonempty := by
        obtain ⟨i, hi⟩ := hex
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      set j0 := (Finset.univ.filter (fun j => x j ≠ 0)).min' hne_filt
      have hj_ne : x j0 ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne_filt)).2
      let a : Kˣ := Units.mk0 (x j0) hj_ne
      let p : Fin (n + 1) → K := ((a⁻¹ : Kˣ) : K) • x
      have hp_mem : p ∈ X := hX a⁻¹ x hx.2
      have hp_norm : normalized p := by
        refine ⟨j0, ?_, ?_⟩
        · simp [p, a, inv_mul_cancel₀ hj_ne]
        · intro i hi
          have hxi : x i = 0 := by
            by_contra hne
            have hle := Finset.min'_le (Finset.univ.filter (fun j => x j ≠ 0)) i
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            exact not_lt_of_ge hle hi
          simp [p, hxi]
      refine ⟨(a, p), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp_mem, hp_norm⟩⟩, ?_⟩
      funext i
      simp [p, a, mul_inv_cancel_left₀ hj_ne]
    · intro ap _
      rfl
  rw [hbij]
  simp_rw [hprod_scale, ← Finset.sum_mul, ← Finset.mul_sum]
  have hchar_sum : (∑ a : Kˣ, ∏ i, χ i (a : K)) =
      if ∀ a : Kˣ, ∏ i, χ i (a : K) = 1 then ((Fintype.card K - 1 : ℕ) : R) else 0 := by
    split_ifs with htriv
    · simp_rw [htriv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [Fintype.card_units]
    · push Not at htriv
      obtain ⟨a0, ha0⟩ := htriv
      set S := ∑ a : Kˣ, ∏ i, χ i (a : K)
      have hmul : (∏ i, χ i (a0 : K)) * S = S := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft a0) _ _ (fun a => ?_)
        simp only [Equiv.coe_mulLeft, Units.val_mul, map_mul, Finset.prod_mul_distrib]
      have hzero : ((∏ i, χ i (a0 : K)) - 1) * S = 0 := by
        rw [sub_mul, one_mul, hmul, sub_self]
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha0)
  rw [hchar_sum]
  split_ifs <;> simp
