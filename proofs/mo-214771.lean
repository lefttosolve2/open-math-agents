import OMAStatements.S_mo_214771

theorem OMA.solution : type_of% @OMA.S_mo_214771.main := by
  intro n
  dsimp only
  simp only [Finset.product_eq_sprod]
  have hsub : (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image (fun ab => Nat.lcm ab.1 ab.2) ⊆
      (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image (fun ab => ab.1 * ab.2) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists] at hx ⊢
    obtain ⟨a, b, ⟨⟨ha1, ha2⟩, hb1, hb2⟩, rfl⟩ := hx
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha1
    have hgb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    refine ⟨a, b / Nat.gcd a b, ⟨⟨ha1, ha2⟩, ?_, ?_⟩, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hb1 hgb) hg
    · exact (Nat.div_le_self _ _).trans hb2
    · rw [Nat.lcm, Nat.mul_div_assoc _ hgb]
  refine ⟨Finset.card_le_card hsub, fun hn => Finset.card_lt_card ?_⟩
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨n * n, ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
    exact ⟨n, n, ⟨⟨by omega, le_rfl⟩, by omega, le_rfl⟩, rfl⟩
  · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists, not_exists,
      not_and]
    intro a b hab h
    obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hab
    have hgl := Nat.gcd_mul_lcm a b
    rw [h] at hgl
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha1
    have hab : a * b ≤ n * n := Nat.mul_le_mul ha2 hb2
    have hnn : 0 < n * n := by positivity
    have hg1 : Nat.gcd a b = 1 := by nlinarith
    rw [hg1, one_mul] at hgl
    have ha : a = n := by nlinarith
    have hb : b = n := by nlinarith
    subst ha hb
    rw [Nat.gcd_self] at hg1
    omega
