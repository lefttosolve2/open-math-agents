import OMAStatements.S_mo_480512

open OMA.S_mo_480512 in
theorem OMA.solution : type_of% @OMA.S_mo_480512.main := by
  have htwoC : (2 : ℂ) ≠ 0 := by
    intro h
    have hre : (2 : ℝ) = 0 := by
      have := congrArg Complex.re h
      simp at this
    exact (by norm_num : (2 : ℝ) ≠ 0) hre
  have hneg1_ne_1C : (-1 : ℂ) ≠ 1 := by
    intro h
    have h2 : (2 : ℂ) = 0 := by
      have := congrArg (fun z : ℂ => z + 1) h
      simpa [one_add_one_eq_two] using this.symm
    exact htwoC h2
  have hr2_mat : stdRepD4 (DihedralGroup.r 2) = -1 := by
    change (Matrix.of ![![(-1 : ℤ), 0], ![0, -1]]).map (Int.castRingHom ℂ) = -1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hcomm :
      (DihedralGroup.r 2 : DihedralGroup 4) =
        DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ * (DihedralGroup.sr 0)⁻¹ := by
    decide
  have hcenterD4 :
      ∀ g : DihedralGroup 4, g ∈ Subgroup.center (DihedralGroup 4) ↔ g = 1 ∨ g = DihedralGroup.r 2 := by
    intro g
    rw [Subgroup.mem_center_iff]
    revert g
    decide
  have hunit9_sq : unit9 * unit9 = 1 := by decide
  have hunit5_sq : unit5 * unit5 = unit9 := by decide
  have hpi_r2_9 : (DihedralGroup.r 2, unit9) ∈ compositumGal := by
    change piG (DihedralGroup.r 2) = piH' unit9
    decide
  have hgen_mem : (⟨(DihedralGroup.r 2, unit9), hpi_r2_9⟩ : compositumGal) ∈ ramSubgroup3 :=
    Or.inr rfl
  have hchar_iff :
      ∀ χ : (ZMod 16)ˣ →* ℂˣ,
        ((∀ p : compositumGal, p ∈ ramSubgroup3 →
            (χ p.1.2 : ℂ) • stdRepD4 p.1.1 = 1) ↔ χ unit9 ≠ 1) ∧
        (χ unit9 ≠ 1 ↔ χ unit9 = -1) ∧
        (χ unit9 = -1 ↔ (χ unit5 : ℂ) = Complex.I ∨ (χ unit5 : ℂ) = -Complex.I) := by
    intro χ
    have hsq : (χ unit9 : ℂ) * (χ unit9 : ℂ) = 1 := by
      have h1 : χ unit9 * χ unit9 = 1 := by
        rw [← map_mul, hunit9_sq, map_one]
      simpa [Units.val_mul] using congrArg Units.val h1
    have hfac : ((χ unit9 : ℂ) - 1) * ((χ unit9 : ℂ) + 1) = 0 := by
      rw [sub_mul, mul_add, mul_one, one_mul, hsq, add_comm (1 : ℂ), sub_self]
    have hcases : χ unit9 = 1 ∨ χ unit9 = -1 := by
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left
        exact Units.ext (sub_eq_zero.mp h1)
      · right
        exact Units.ext (eq_neg_of_add_eq_zero_left h2)
    have hne_iff : χ unit9 ≠ 1 ↔ χ unit9 = -1 := by
      constructor
      · intro hne
        rcases hcases with h1 | h2
        · exact absurd h1 hne
        · exact h2
      · intro hm1 h1
        rw [h1] at hm1
        exact hneg1_ne_1C (congrArg Units.val hm1).symm
    have h5_sq : (χ unit5 : ℂ) * (χ unit5 : ℂ) = (χ unit9 : ℂ) := by
      have h1 : χ unit5 * χ unit5 = χ unit9 := by
        rw [← map_mul, hunit5_sq]
      simpa [Units.val_mul] using congrArg Units.val h1
    have h5_iff : χ unit9 = -1 ↔ (χ unit5 : ℂ) = Complex.I ∨ (χ unit5 : ℂ) = -Complex.I := by
      constructor
      · intro hm1
        have hval : (χ unit9 : ℂ) = -1 := congrArg Units.val hm1
        have hfac5 : ((χ unit5 : ℂ) - Complex.I) * ((χ unit5 : ℂ) + Complex.I) = 0 := by
          rw [sub_mul, mul_add, mul_add, Complex.I_mul_I, h5_sq, hval,
            mul_comm (χ unit5 : ℂ) Complex.I, add_comm (-1 : ℂ), sub_self]
        rcases mul_eq_zero.mp hfac5 with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      · intro hI
        apply Units.ext
        change (χ unit9 : ℂ) = -1
        rw [← h5_sq]
        rcases hI with hI | hI <;> rw [hI] <;> simp
    have htriv_iff :
        (∀ p : compositumGal, p ∈ ramSubgroup3 →
            (χ p.1.2 : ℂ) • stdRepD4 p.1.1 = 1) ↔ χ unit9 ≠ 1 := by
      rw [hne_iff]
      constructor
      · intro htriv
        have h0 := htriv ⟨(DihedralGroup.r 2, unit9), hpi_r2_9⟩ hgen_mem
        dsimp only at h0
        rw [hr2_mat] at h0
        have hentry := congrFun (congrFun h0 0) 0
        simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_neg_one] at hentry
        exact Units.ext (neg_eq_iff_eq_neg.mp hentry)
      · intro hm1 p hp
        rcases hp with hp | hp
        · have hp1 : p.1.1 = 1 := congrArg Prod.fst hp
          have hp2 : p.1.2 = 1 := congrArg Prod.snd hp
          rw [hp1, hp2, map_one, map_one]
          simp
        · have hp1 : p.1.1 = DihedralGroup.r 2 := congrArg Prod.fst hp
          have hp2 : p.1.2 = unit9 := congrArg Prod.snd hp
          rw [hp1, hp2, hr2_mat, hm1]
          simp
    exact ⟨htriv_iff, hne_iff, h5_iff⟩
  refine ⟨⟨?_, ?_, hcomm, hcenterD4, hr2_mat, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, hchar_iff, ?_, ?_⟩⟩
  · -- Part 1a: stdRepD4 is faithful (injective)
    intro x y hxy
    have hinj :
        ∀ A B : Matrix (Fin 2) (Fin 2) ℤ,
          A.map (Int.castRingHom ℂ) = B.map (Int.castRingHom ℂ) → A = B := by
      intro A B hAB
      ext i j
      exact Int.cast_injective (congrFun (congrFun hAB i) j)
    have hZ := hinj _ _ hxy
    clear hxy
    revert x y hZ
    decide
  · -- Part 1b: stdRepD4 is irreducible over ℂ (no common eigenvector of r and s)
    intro v ⟨c₁, h1⟩ ⟨c₂, h2⟩
    have hr1_mat : stdRepD4 (DihedralGroup.r 1) = Matrix.of ![![0, -1], ![1, 0]] := by
      change (Matrix.of ![![(0 : ℤ), -1], ![1, 0]]).map (Int.castRingHom ℂ) =
        Matrix.of ![![0, -1], ![1, 0]]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hsr0_mat : stdRepD4 (DihedralGroup.sr 0) = Matrix.of ![![1, 0], ![0, -1]] := by
      change (Matrix.of ![![(1 : ℤ), 0], ![0, -1]]).map (Int.castRingHom ℂ) =
        Matrix.of ![![1, 0], ![0, -1]]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hr1_mat] at h1
    rw [hsr0_mat] at h2
    have h1_0 : -v 1 = c₁ * v 0 := by
      have := congrFun h1 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have h1_1 : v 0 = c₁ * v 1 := by
      have := congrFun h1 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have h2_0 : v 0 = c₂ * v 0 := by
      have := congrFun h2 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have h2_1 : -v 1 = c₂ * v 1 := by
      have := congrFun h2 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have hv0 : v 0 = 0 := by
      by_contra hne
      have hc2 : c₂ = 1 := by
        have hmul : (c₂ - 1) * v 0 = 0 := by
          rw [sub_mul, one_mul, ← h2_0, sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)
      rw [hc2, one_mul] at h2_1
      have hv1 : v 1 = 0 := by
        have h2v1 : (2 : ℂ) * v 1 = 0 := by
          have := congrArg (fun z : ℂ => z + v 1) h2_1
          simpa [two_mul] using this.symm
        exact (mul_eq_zero.mp h2v1).resolve_left htwoC
      rw [hv1, mul_zero] at h1_1
      exact hne h1_1
    have hv1 : v 1 = 0 := by
      rw [hv0, mul_zero] at h1_0
      exact neg_eq_zero.mp h1_0
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  · -- Part 1c: No 1D character factoring through D₄ can trivialize ρ ⊗ χ on G³ = Z(D₄)
    intro χ
    have hχr2 : χ (DihedralGroup.r 2) = 1 := by
      rw [hcomm, map_mul, map_mul, map_mul, map_inv, map_inv]
      rw [mul_comm (χ (DihedralGroup.r 1)) (χ (DihedralGroup.sr 0)), mul_assoc,
        mul_assoc, ← mul_assoc (χ (DihedralGroup.r 1)), mul_inv_cancel, one_mul, mul_inv_cancel]
    refine ⟨hχr2, ?_⟩
    rw [hχr2, hr2_mat]
    intro h
    have hentry := congrFun (congrFun h 0) 0
    simp only [Units.val_one, one_smul, Matrix.neg_apply, Matrix.one_apply_eq] at hentry
    exact hneg1_ne_1C hentry
  · -- Part 2a: piG is surjective
    decide
  · -- Part 2b: ker(piG) = {1, r²}
    decide
  · -- Part 2c: piH' is surjective
    decide
  · -- Part 2d: ker(piH') = {1, 9}
    decide
  · -- Part 2e: |G'| = 16
    let _ : DecidablePred (· ∈ compositumGal) := fun p =>
      inferInstanceAs (Decidable (piG p.1 = piH' p.2))
    rw [Nat.card_eq_fintype_card]
    decide
  · -- Part 2f: |(G')³| = 2
    let _ : DecidablePred (· ∈ compositumGal) := fun p =>
      inferInstanceAs (Decidable (piG p.1 = piH' p.2))
    let _ : DecidablePred (· ∈ ramSubgroup3) := fun p =>
      inferInstanceAs (Decidable (p.1 = (1, 1) ∨ p.1 = (DihedralGroup.r 2, unit9)))
    rw [Nat.card_eq_fintype_card]
    decide
  · -- Part 2g: (G')³ ≤ Z(G')
    intro p hp
    rw [Subgroup.mem_center_iff]
    intro q
    apply Subtype.ext
    rcases hp with hp | hp
    · change (q.1.1 * p.1.1, q.1.2 * p.1.2) = (p.1.1 * q.1.1, p.1.2 * q.1.2)
      rw [hp]
      simp
    · change (q.1.1 * p.1.1, q.1.2 * p.1.2) = (p.1.1 * q.1.1, p.1.2 * q.1.2)
      rw [hp]
      apply Prod.ext
      · exact ((Subgroup.mem_center_iff.mp ((hcenterD4 (DihedralGroup.r 2)).mpr (Or.inr rfl))) q.1.1)
      · exact mul_comm q.1.2 unit9
  · -- Part 2h: Uniqueness of (G')³ among order-2 subgroups surjecting onto G³ and (H')³
    intro K ⟨a, ha1, hK⟩ ⟨p1, hp1, hp1_r2⟩ ⟨p2, hp2, hp2_9⟩
    have hr2_ne_1 : (DihedralGroup.r 2 : DihedralGroup 4) ≠ 1 := by decide
    have h9_ne_1 : unit9 ≠ 1 := by decide
    have hp1_eq : p1 = a := by
      rcases (hK p1).mp hp1 with rfl | rfl
      · exact absurd hp1_r2.symm hr2_ne_1
      · rfl
    have hp2_eq : p2 = a := by
      rcases (hK p2).mp hp2 with rfl | rfl
      · exact absurd hp2_9.symm h9_ne_1
      · rfl
    have ha_val : a.1 = (DihedralGroup.r 2, unit9) :=
      Prod.ext (hp1_eq ▸ hp1_r2) (hp2_eq ▸ hp2_9)
    ext p
    rw [hK p]
    change (p = 1 ∨ p = a) ↔ (p.1 = (1, 1) ∨ p.1 = (DihedralGroup.r 2, unit9))
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ha_val
    · rintro (h | h)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext (h.trans ha_val.symm))
  · -- Part 3a: Existence of χ : (ℤ/16ℤ)ˣ →* ℂˣ with χ(9) ≠ 1
    let uI : ℂˣ := ⟨Complex.I, -Complex.I, by simp, by simp⟩
    let exp4 : (ZMod 16)ˣ → ZMod 4 := fun u =>
      match u.val.val with
      | 1 => 0
      | 15 => 0
      | 5 => 1
      | 11 => 1
      | 9 => 2
      | 7 => 2
      | _ => 3
    have hexp4_mul : ∀ u v : (ZMod 16)ˣ, exp4 (u * v) = exp4 u + exp4 v := by decide
    have huI4 : uI ^ 4 = 1 := by
      apply Units.ext
      change Complex.I ^ 4 = 1
      norm_num
    have huI_add : ∀ a b : ZMod 4, uI ^ (a + b).val = uI ^ a.val * uI ^ b.val := by
      intro a b
      rw [ZMod.val_add, ← pow_add]
      have hdiv := (Nat.div_add_mod (a.val + b.val) 4).symm
      conv_rhs => rw [hdiv, pow_add, pow_mul, huI4, one_pow, one_mul]
    let χ0 : (ZMod 16)ˣ →* ℂˣ :=
      { toFun := fun u => uI ^ (exp4 u).val
        map_one' := by
          change uI ^ (0 : ZMod 4).val = 1
          simp
        map_mul' := fun u v => by rw [hexp4_mul, huI_add] }
    refine ⟨χ0, ?_⟩
    intro h
    have hval : (χ0 unit9 : ℂ) = 1 := congrArg Units.val h
    have hval2 : (χ0 unit9 : ℂ) = -1 := by
      change (uI ^ 2 : ℂˣ).val = -1
      simp [uI, sq]
    rw [hval2] at hval
    exact hneg1_ne_1C hval
  · -- Part 3c: No real-valued character χ : (ℤ/16ℤ)ˣ →* ℝˣ satisfies χ(9) = -1
    rintro ⟨χ, hχ⟩
    have hsq : (χ unit5 : ℝ) ^ 2 = -1 := by
      have h1 : χ unit5 * χ unit5 = χ unit9 := by
        rw [← map_mul, hunit5_sq]
      have h2 : (χ unit5 : ℝ) * (χ unit5 : ℝ) = (χ unit9 : ℝ) := by
        simpa [Units.val_mul] using congrArg Units.val h1
      rw [sq, h2, hχ]
      rfl
    have hnn : (0 : ℝ) ≤ (χ unit5 : ℝ) ^ 2 := sq_nonneg (χ unit5 : ℝ)
    rw [hsq] at hnn
    exact (by norm_num : ¬ ((0 : ℝ) ≤ -1)) hnn
  · -- Part 3d: Weil-group / Herbrand pullback characterization
    intro W _ q W3 hmap χ
    rw [← (hchar_iff χ).1]
    constructor
    · intro hW p hp
      rw [← hmap] at hp
      rcases hp with ⟨w, hw, rfl⟩
      exact hW w hw
    · intro hG w hw
      have hqw : q w ∈ ramSubgroup3 := by
        rw [← hmap]
        exact ⟨w, hw, rfl⟩
      exact hG (q w) hqw
