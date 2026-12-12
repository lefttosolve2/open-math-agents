import OMAStatements.S_mo_227004

open OMA.S_mo_227004

private lemma torsion_free_rat_equiv_bijective
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (j : A →+ B)
    (htf : IsTorsionFreeGroup B) (hrat : IsRationalEquiv j)
    (s : B →+ A) (hs : ∀ x : A, s (j x) = x) :
    Function.Bijective j := by
  refine ⟨hrat.1, ?_⟩
  intro y
  obtain ⟨k, hk, x, hkx⟩ := hrat.2 y
  refine ⟨s y, ?_⟩
  have h1 : k • s y = x := by
    rw [← map_nsmul, hkx, hs]
  have h2 : k • (j (s y) - y) = 0 := by
    rw [smul_sub, ← map_nsmul, h1, hkx, sub_self]
  exact sub_eq_zero.mp (htf k (j (s y) - y) hk h2)

theorem OMA.solution : type_of% @OMA.S_mo_227004.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ n m e₁ e₂ he₁ he₂
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [karDirectSum, Matrix.fromBlocks_multiply, he₁, he₂,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    · simp only [karCompl, sub_mul, mul_sub, one_mul, mul_one, he₁, sub_self, sub_zero]
    · simp only [karCompl, mul_sub, mul_one, he₁, sub_self]
    · simp only [karCompl, sub_mul, one_mul, he₁, sub_self]
    · simp only [karCompl, add_sub_cancel]
  · intro A B _ _ j htf hrat s hs
    exact torsion_free_rat_equiv_bijective j htf hrat s hs
  · intro R M N _ _ actM actN hactM0 hactN_add f hf_act hf0_inj hfbij
    have hpos_inv : ∀ (s : ∀ i, N i →+ M i), (∀ i x, s i (f i x) = x) →
        ∀ i : ℕ, 1 ≤ i → ∀ y : N i, f i (s i y) = y := by
      intro s hs i hi y
      obtain ⟨x, rfl⟩ := (hfbij i hi).2 y
      rw [hs i x]
    refine ⟨hpos_inv, ?_, ?_⟩
    · intro htf hrat s hs i
      cases i with
      | zero => exact torsion_free_rat_equiv_bijective (f 0) htf hrat (s 0) (hs 0)
      | succ k => exact hfbij (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    · intro s₀ hs₀ hs₀_act
      constructor
      · rintro ⟨s, hs0_eq, hs_ret, hs_act⟩ i hi r y hy
        have hpos : f (i + 0) (s (i + 0) (actN i 0 r y)) = actN i 0 r y :=
          hpos_inv s hs_ret (i + 0) (by omega) (actN i 0 r y)
        rw [← hpos, hs_act i 0 r y, hs0_eq, hy, hactM0, map_zero]
      · intro hann
        let invPos : ∀ i : ℕ, 1 ≤ i → N i →+ M i := fun i hi =>
          (AddEquiv.ofBijective (f i) (hfbij i hi)).symm.toAddMonoidHom
        have hinv_left : ∀ (i : ℕ) (hi : 1 ≤ i) (x : M i), invPos i hi (f i x) = x :=
          fun i hi x => (AddEquiv.ofBijective (f i) (hfbij i hi)).symm_apply_apply x
        have hinv_right : ∀ (i : ℕ) (hi : 1 ≤ i) (y : N i), f i (invPos i hi y) = y :=
          fun i hi y => (AddEquiv.ofBijective (f i) (hfbij i hi)).apply_symm_apply y
        let s : ∀ i : ℕ, N i →+ M i := fun i =>
          if hi : 1 ≤ i then invPos i hi else
            (Nat.eq_zero_of_not_pos (by omega : ¬ 0 < i)) ▸ s₀
        have hs0 : s 0 = s₀ := dif_neg (by omega)
        have hs_pos : ∀ (i : ℕ) (hi : 1 ≤ i), s i = invPos i hi := by
          intro i hi
          simp only [s, hi, ↓reduceDIte]
        have hs_ret : ∀ i x, s i (f i x) = x := by
          intro i x
          cases i with
          | zero => rw [hs0]; exact hs₀ x
          | succ k =>
            have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
            rw [hs_pos (k + 1) hk]
            exact hinv_left (k + 1) hk x
        refine ⟨s, hs0, hs_ret, ?_⟩
        intro i j r y
        cases j with
        | zero =>
          cases i with
          | zero =>
            simpa only [Nat.add_zero, hs0] using hs₀_act r y
          | succ k =>
            have hi : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
            have hker : s₀ (y - f 0 (s₀ y)) = 0 := by
              rw [map_sub, hs₀, sub_self]
            have hy_decomp : y = f 0 (s₀ y) + (y - f 0 (s₀ y)) :=
              (add_sub_cancel (f 0 (s₀ y)) y).symm
            have hact_y : actN (k + 1) 0 r y = f (k + 1 + 0) (actM (k + 1) 0 r (s₀ y)) := by
              conv_lhs => rw [hy_decomp]
              rw [hactN_add, hann (k + 1) hi r _ hker, add_zero (actN (k + 1) 0 r (f 0 (s₀ y))), hf_act]
            rw [hact_y, hs_ret, hs0]
        | succ l =>
          have hj : 1 ≤ l + 1 := Nat.succ_le_succ (Nat.zero_le l)
          have hy_eq : f (l + 1) (s (l + 1) y) = y := by
            rw [hs_pos (l + 1) hj]
            exact hinv_right (l + 1) hj y
          calc s (i + (l + 1)) (actN i (l + 1) r y)
              = s (i + (l + 1)) (actN i (l + 1) r (f (l + 1) (s (l + 1) y))) := by rw [hy_eq]
            _ = s (i + (l + 1)) (f (i + (l + 1)) (actM i (l + 1) r (s (l + 1) y))) := by
                rw [hf_act]
            _ = actM i (l + 1) r (s (l + 1) y) := hs_ret _ _
