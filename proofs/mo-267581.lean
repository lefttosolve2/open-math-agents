import OMAStatements.S_mo_267581

theorem OMA.solution : type_of% @OMA.S_mo_267581.main := by
  intro n hn l
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · rintro ⟨x, hx_ne, hsum, hpart⟩
    have hxi : ∀ i : Fin n, x i ^ n = l * ∏ j, x j := by
      intro i
      have h1 := congrArg (· * x i) (hpart i)
      have hpow : x i ^ (n - 1) * x i = x i ^ n := by
        conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
      have hprod : (∏ j ∈ Finset.univ.erase i, x j) * x i = ∏ j, x j := by
        rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have h2 : (n : ℂ) * x i ^ n = (n : ℂ) * (l * ∏ j, x j) := by
        calc (n : ℂ) * x i ^ n = (n : ℂ) * x i ^ (n - 1) * x i := by rw [mul_assoc, hpow]
          _ = (n : ℂ) * l * (∏ j ∈ Finset.univ.erase i, x j) * x i := h1
          _ = (n : ℂ) * (l * ∏ j, x j) := by rw [mul_assoc, mul_assoc, hprod]
      exact mul_left_cancel₀ hn_ne h2
    have hprod_ne : (∏ j, x j) ≠ 0 := by
      intro h0
      apply hx_ne
      funext i
      have hi := hxi i
      rw [h0, mul_zero] at hi
      exact eq_zero_of_pow_eq_zero hi
    have hpow_prod : (∏ i, x i) ^ n = l ^ n * (∏ i, x i) ^ n := by
      calc (∏ i, x i) ^ n = ∏ i : Fin n, x i ^ n := (Finset.prod_pow _ _ _).symm
        _ = ∏ _i : Fin n, (l * ∏ j, x j) := Finset.prod_congr rfl fun i _ => hxi i
        _ = (l * ∏ j, x j) ^ n := by simp
        _ = l ^ n * (∏ j, x j) ^ n := mul_pow _ _ _
    have hpow_ne : (∏ i, x i) ^ n ≠ 0 := pow_ne_zero n hprod_ne
    exact (mul_right_cancel₀ hpow_ne (by simpa using hpow_prod.symm))
  · intro hl
    have hl_ne : l ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hl
      exact zero_ne_one hl
    let i0 : Fin n := ⟨0, hn_pos⟩
    let x : Fin n → ℂ := fun i => if i = i0 then l⁻¹ else 1
    have hprod : ∏ i, x i = l⁻¹ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
      have hrest : ∏ i ∈ Finset.univ.erase i0, x i = 1 :=
        Finset.prod_eq_one fun i hi => if_neg (Finset.mem_erase.mp hi).1
      simp [x, hrest]
    refine ⟨x, ?_, ?_, ?_⟩
    · intro h0
      have := congrFun h0 i0
      simp [x] at this
      exact hl_ne this
    · have hsum_x : ∑ i, x i ^ n = (n : ℂ) := by
        have hterm : ∀ i : Fin n, x i ^ n = 1 := by
          intro i
          by_cases hi : i = i0
          · subst hi; simp [x, inv_pow, hl]
          · simp [x, hi]
        simp_rw [hterm]
        simp
      rw [hsum_x, hprod, mul_assoc, mul_inv_cancel₀ hl_ne, mul_one]
    · intro i
      by_cases hi : i = i0
      · subst hi
        have hrest : ∏ j ∈ Finset.univ.erase i0, x j = 1 :=
          Finset.prod_eq_one fun j hj => if_neg (Finset.mem_erase.mp hj).1
        rw [hrest, mul_one]
        simp only [x, ↓reduceIte, inv_pow]
        have hinv : (l ^ (n - 1))⁻¹ = l := by
          rw [inv_eq_iff_eq_inv]
          apply eq_inv_of_mul_eq_one_left
          calc l ^ (n - 1) * l = l ^ n := by
                conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
            _ = 1 := hl
        rw [hinv]
      · have hrest : ∏ j ∈ Finset.univ.erase i, x j = l⁻¹ := by
          have hmem : i0 ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase _ _ hmem]
          have hrest2 : ∏ j ∈ (Finset.univ.erase i).erase i0, x j = 1 :=
            Finset.prod_eq_one fun j hj => if_neg (Finset.mem_erase.mp hj).1
          simp [x, hrest2]
        rw [hrest, mul_assoc, mul_inv_cancel₀ hl_ne, mul_one]
        simp [x, hi]
