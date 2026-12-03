import OMAStatements.S_mo_297397

open OMA.S_mo_297397 in
theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  have hL : ∑ n ∈ Finset.Ioc 0 N, M (N / n) =
      ∑ k ∈ Finset.Ioc 0 N, ((N / k : ℕ) : ℤ) * ArithmeticFunction.moebius k := by
    have e1 : ∀ n ∈ Finset.Ioc 0 N, M (N / n) =
        ∑ k ∈ Finset.Ioc 0 N, if n ≤ N / k then ArithmeticFunction.moebius k else 0 := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      rw [M, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_filter]
      constructor
      · rintro ⟨hk0, hk⟩
        have h1 : k * n ≤ N := (Nat.le_div_iff_mul_le hn.1).mp hk
        refine ⟨⟨hk0, ?_⟩, ?_⟩
        · exact le_trans (Nat.le_mul_of_pos_right k hn.1) h1
        · exact (Nat.le_div_iff_mul_le hk0).mpr (by rw [mul_comm]; exact h1)
      · rintro ⟨⟨hk0, -⟩, hk⟩
        have h1 : n * k ≤ N := (Nat.le_div_iff_mul_le hk0).mp hk
        exact ⟨hk0, (Nat.le_div_iff_mul_le hn.1).mpr (by rw [mul_comm]; exact h1)⟩
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    have : (Finset.Ioc 0 N).filter (fun n => n ≤ N / k) = Finset.Ioc 0 (N / k) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h0, -⟩, h⟩
        exact ⟨h0, h⟩
      · rintro ⟨h0, h⟩
        exact ⟨⟨h0, le_trans h (Nat.div_le_self N k)⟩, h⟩
    rw [this, Nat.card_Ioc, Nat.sub_zero]
  have hR : ∑ k ∈ Finset.Ioc 0 N, ((N / k : ℕ) : ℤ) * ArithmeticFunction.moebius k = 1 := by
    have e2 : ∀ k ∈ Finset.Ioc 0 N, ((N / k : ℕ) : ℤ) * ArithmeticFunction.moebius k =
        ∑ m ∈ Finset.Ioc 0 N, if k ∣ m then ArithmeticFunction.moebius k else 0 := by
      intro k _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
    rw [Finset.sum_congr rfl e2, Finset.sum_comm]
    have e3 : ∀ m ∈ Finset.Ioc 0 N,
        (∑ k ∈ Finset.Ioc 0 N, if k ∣ m then ArithmeticFunction.moebius k else 0) =
        if m = 1 then 1 else 0 := by
      intro m hm
      rw [Finset.mem_Ioc] at hm
      rw [← Finset.sum_filter]
      have hdiv : (Finset.Ioc 0 N).filter (fun k => k ∣ m) = m.divisors := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
        constructor
        · rintro ⟨-, h⟩
          exact ⟨h, by omega⟩
        · rintro ⟨h, -⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos h hm.1, le_trans (Nat.le_of_dvd hm.1 h) hm.2⟩, h⟩
      rw [hdiv, ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
        ArithmeticFunction.one_apply]
    rw [Finset.sum_congr rfl e3, Finset.sum_ite_eq', if_pos (by simp only [Finset.mem_Ioc]; omega)]
  rw [hL, hR]
