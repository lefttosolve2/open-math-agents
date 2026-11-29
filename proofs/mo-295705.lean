import OMAStatements.S_mo_295705

open OMA.S_mo_295705 Finset

theorem OMA.solution : type_of% @OMA.S_mo_295705.main := by
  classical
  constructor
  · refine ⟨by norm_num, ?_⟩
    intro V W _ _ _ _ E hcard hE
    let k : ℝ := Fintype.card V
    let M : ℝ := E.card
    let d (i : V) : ℝ := (E.filter fun e => e.1 = i).card
    let e (j : W) : ℝ := (E.filter fun x => x.2 = j).card
    have hW : (Fintype.card W : ℝ) = k := by
      dsimp [k]
      exact_mod_cast hcard.symm
    change M ≤ k * (Fintype.card W : ℝ) / 2 at hE
    rw [hW] at hE
    push_cast
    change (∑ x ∈ E, (d x.1 + e x.2)) ≤
      (1 - 1/4) * (k + (Fintype.card W : ℝ)) * M
    rw [hW]
    have hkn : 0 ≤ k := Nat.cast_nonneg _
    by_cases h0 : k = 0
    · have hM : E.card = 0 := by
        have h : M ≤ 0 := by simpa [h0] using hE
        have hz : (E.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg E.card)
        exact_mod_cast hz
      simp [Finset.card_eq_zero.mp hM, h0]
    have hk : 0 < k := lt_of_le_of_ne hkn (Ne.symm h0)
    have hd (i : V) : d i ≤ k := by
      rw [← hW]
      dsimp [d]
      exact_mod_cast (show (E.filter fun x => x.1 = i).card ≤ Fintype.card W from
        Finset.card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) (by
          intro x hx y hy h
          exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h))
    have he (j : W) : e j ≤ k := by
      dsimp [e, k]
      exact_mod_cast (show (E.filter fun x => x.2 = j).card ≤ Fintype.card V from
        Finset.card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) (by
          intro x hx y hy h
          exact Prod.ext h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)))
    have hds : (∑ i, d i) = M := by
      change (∑ i, ((E.filter fun x => x.1 = i).card : ℝ)) = (E.card : ℝ)
      simp_rw [← Finset.sum_boole]
      rw [Finset.sum_comm]
      simp
    have hes : (∑ j, e j) = M := by
      change (∑ j, ((E.filter fun x => x.2 = j).card : ℝ)) = (E.card : ℝ)
      simp_rw [← Finset.sum_boole]
      rw [Finset.sum_comm]
      simp
    have hpair : (∑ x ∈ E, d x.1 * e x.2) ≤ M*M := by
      calc
        _ ≤ ∑ x : V × W, d x.1 * e x.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by
            exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hes, ← Finset.sum_mul, hds]
    have hsum : (∑ x ∈ E, k * (d x.1 + e x.2)) ≤
        ∑ x ∈ E, (k*k + d x.1*e x.2) := by
      apply Finset.sum_le_sum
      intro x _
      nlinarith [mul_nonneg (sub_nonneg.mpr (hd x.1)) (sub_nonneg.mpr (he x.2))]
    rw [← Finset.mul_sum] at hsum
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    apply (mul_le_mul_iff_right₀ hk).mp
    have hm : 0 ≤ M := Nat.cast_nonneg _
    have hh := mul_nonneg hm (show 0 ≤ k*k/2 - M from sub_nonneg.mpr hE)
    simp only [Finset.sum_add_distrib]
    change _ ≤ M * (k*k) + _ at hsum
    nlinarith
  · intro c hc
    have h := hc.2 (Fin 2) (Fin 2) ({(0,0),(0,1)} : Finset (Fin 2 × Fin 2)) (by rfl) (by norm_num [Finset.card_insert_of_notMem, show (0 : Fin 2) ≠ 1 by decide])
    norm_num [Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide] at h
    linarith