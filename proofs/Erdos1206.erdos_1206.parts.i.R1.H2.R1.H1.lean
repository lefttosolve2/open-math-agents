import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1

/-! Extend a cube-Sidon construction from dyadic intervals to all positive lengths. -/

private theorem sidon_of_no_nested_collision (A : Finset ℕ)
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a < c → c ≤ d → d < b → a ^ 3 + b ^ 3 ≠ c ^ 3 + d ^ 3)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (eq : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have first_le {x y u v : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv : v ∈ A)
      (huv : u ≤ v) (he : x ^ 3 + y ^ 3 = u ^ 3 + v ^ 3) : u ≤ x := by
    by_contra! hxu
    have hvy : v < y := by
      by_contra! hyv
      have hx3 : x ^ 3 < u ^ 3 := by gcongr
      have hy3 : y ^ 3 ≤ v ^ 3 := by gcongr
      omega
    exact h x hx y hy u hu v hv hxu huv hvy he
  have ordered {x y u v : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv : v ∈ A)
      (hxy : x ≤ y) (huv : u ≤ v) (he : x ^ 3 + y ^ 3 = u ^ 3 + v ^ 3) :
      x = u ∧ y = v := by
    have hxu := le_antisymm (first_le hu hv hx hy hxy he.symm) (first_le hx hy hu hv huv he)
    subst u
    exact ⟨rfl, Nat.pow_left_injective (by decide : 3 ≠ 0) (Nat.add_left_cancel he)⟩
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact Or.inl (ordered ha hb hc hd hab hcd eq)
  · exact Or.inr (ordered ha hb hd hc hab hdc (by simpa only [Nat.add_comm (d ^ 3)] using eq))
  · obtain ⟨hbc, had⟩ := ordered hb ha hc hd hba hcd (by simpa only [Nat.add_comm (b ^ 3)] using eq)
    exact Or.inr ⟨had, hbc⟩
  · obtain ⟨hbd, hac⟩ := ordered hb ha hd hc hba hdc (by omega)
    exact Or.inl ⟨hac, hbd⟩

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1.H1 := by
  rintro ⟨K, hK, h⟩
  refine ⟨2 * K, by omega, ?_⟩
  intro N hN
  let m := Nat.log 2 N
  have hlo : 2 ^ m ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hhi : N < 2 ^ m * 2 := by
    simpa [m, pow_succ] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  obtain ⟨A, hA, hsidon, hsize⟩ := h m
  refine ⟨A, hA.trans (Finset.Icc_subset_Icc le_rfl hlo), ?_, ?_⟩
  · intro a ha b hb c hc d hd eq
    exact sidon_of_no_nested_collision A hsidon ha hb hc hd eq
  · calc N ≤ 2 * 2 ^ m := by omega
         _ ≤ 2 * (K * A.card) := Nat.mul_le_mul_left 2 hsize
         _ = 2 * K * A.card := (Nat.mul_assoc _ _ _).symm
