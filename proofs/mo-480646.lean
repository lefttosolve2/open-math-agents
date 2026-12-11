import OMAStatements.S_mo_480646

open MvPolynomial OMA.S_mo_480646

theorem OMA.solution : type_of% @OMA.S_mo_480646.main := by
  intro n k hn hk hinj
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  let i0 : Fin n := ⟨0, h0⟩
  let i1 : Fin n := ⟨1, h1⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let T : ℕ → (Fin n →₀ ℕ) := fun m => Finsupp.single i0 (k - m) + Finsupp.single i1 m
  let P : MvPolynomial (Fin n) ℂ :=
    ∑ m ∈ Finset.range (k + 1), ((-1 : ℂ) ^ m * (k.choose m : ℂ)) • monomial (T m) 1
  have hP_hom : P ∈ homogeneousSubmodule (Fin n) ℂ k := by
    rw [mem_homogeneousSubmodule]
    apply IsHomogeneous.sum
    intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hmon : (monomial (T m) (1 : ℂ)).IsHomogeneous k := by
      refine isHomogeneous_monomial 1 ?_
      rw [Finsupp.degree_eq_sum]
      simp only [T, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib,
        Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      omega
    exact fun d hd => hmon (fun h0' => hd (by simp [coeff_smul, h0']))
  have hP_ne : (⟨P, hP_hom⟩ : homogeneousSubmodule (Fin n) ℂ k) ≠ 0 := by
    intro h0'
    have hval : P = 0 := congrArg Subtype.val h0'
    have hcoeff : coeff (T 0) P = 0 := by rw [hval, coeff_zero]
    have hT0 : ∀ m ∈ Finset.range (k + 1), T m = T 0 ↔ m = 0 := by
      intro m _
      constructor
      · intro hEq
        have := congrArg (fun f : Fin n →₀ ℕ => f i1) hEq
        simpa [T, Finsupp.single_apply, hi01, hi01.symm] using this
      · rintro rfl; rfl
    rw [coeff_sum] at hcoeff
    simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero] at hcoeff
    rw [Finset.sum_eq_single 0] at hcoeff
    · simp at hcoeff
    · intro m hm hne
      rw [if_neg (mt (hT0 m hm).mp hne)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hnot
  have hstep_T : ∀ m ≤ k, tableauStep h0 (T m) =
      ((k - m : ℕ) : ℂ) • monomial (Finsupp.single i0 (k + 1 - m) + Finsupp.single i1 m) 1 +
      (m : ℂ) • monomial (Finsupp.single i0 (k + 2 - m) + Finsupp.single i1 (m - 1)) 1 := by
    intro m hmk
    unfold tableauStep
    have hsum : ∑ i : Fin n, ((T m) i : ℂ) • monomial (T m - Finsupp.single i 1 + Finsupp.single i0 1) (1 : ℂ) =
        ((k - m : ℕ) : ℂ) • monomial (T m - Finsupp.single i0 1 + Finsupp.single i0 1) 1 +
        (m : ℂ) • monomial (T m - Finsupp.single i1 1 + Finsupp.single i0 1) 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
          ((T m) i : ℂ) • monomial (T m - Finsupp.single i 1 + Finsupp.single i0 1) (1 : ℂ) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [T, hne0.symm, hne1.symm]
      rw [hrest, add_zero]
      simp [T, hi01, hi01.symm]
    rw [hsum, mul_add, mul_smul_comm, mul_smul_comm]
    congr 1
    · by_cases hkm : k - m = 0
      · simp [hkm]
      · congr 1
        rw [X, monomial_mul, one_mul]
        apply congrArg (fun d => monomial d (1 : ℂ))
        ext j
        change ((Finsupp.single i0 1 + (T m - Finsupp.single i0 1 + Finsupp.single i0 1) : Fin n →₀ ℕ) j) =
          ((Finsupp.single i0 (k + 1 - m) + Finsupp.single i1 m : Fin n →₀ ℕ) j)
        simp only [T, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
        by_cases hj0 : i0 = j
        · subst hj0; simp [hi01.symm]; omega
        · by_cases hj1 : i1 = j
          · subst hj1; simp [hi01]
          · simp [hj0, hj1]
    · by_cases hm0 : m = 0
      · simp [hm0]
      · congr 1
        rw [X, monomial_mul, one_mul]
        apply congrArg (fun d => monomial d (1 : ℂ))
        ext j
        change ((Finsupp.single i0 1 + (T m - Finsupp.single i1 1 + Finsupp.single i0 1) : Fin n →₀ ℕ) j) =
          ((Finsupp.single i0 (k + 2 - m) + Finsupp.single i1 (m - 1) : Fin n →₀ ℕ) j)
        simp only [T, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
        by_cases hj0 : i0 = j
        · subst hj0; simp [hi01.symm]; omega
        · by_cases hj1 : i1 = j
          · subst hj1; simp [hi01]
          · simp [hj0, hj1]
  have hmap_P : tableauMap n k h0 ⟨P, hP_hom⟩ = 0 := by
    apply Subtype.ext
    change rawTableauMap h0 P = 0
    simp only [P, map_sum, map_smul]
    have hmon_map : ∀ m, rawTableauMap h0 (monomial (T m) 1) = tableauStep h0 (T m) := by
      intro m
      change rawTableauFun h0 (monomial (T m) 1) = tableauStep h0 (T m)
      unfold rawTableauFun
      rw [support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl, one_smul]
    let f : ℕ → MvPolynomial (Fin n) ℂ := fun m =>
      ((-1 : ℂ) ^ m * (k.choose m : ℂ) * ((k - m : ℕ) : ℂ)) •
        monomial (Finsupp.single i0 (k + 1 - m) + Finsupp.single i1 m) 1
    have hterm : ∀ m ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ m * (k.choose m : ℂ)) • rawTableauMap h0 (monomial (T m) 1) =
        f m - (if m = 0 then 0 else f (m - 1)) := by
      intro m hm
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [hmon_map, hstep_T m hmk, smul_add, smul_smul, smul_smul]
      by_cases hm0 : m = 0
      · subst hm0; simp [f]
      · rw [if_neg hm0, sub_eq_add_neg]
        congr 1
        have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
        have hchoose : (k.choose m : ℂ) * (m : ℂ) = (k.choose (m - 1) : ℂ) * ((k - (m - 1) : ℕ) : ℂ) := by
          have hnat : k.choose m * m = k.choose (m - 1) * (k - (m - 1)) := by
            have := Nat.choose_succ_right_eq k (m - 1)
            rw [hm1] at this
            linarith
          exact_mod_cast hnat
        have hsign : (-1 : ℂ) ^ m = -((-1 : ℂ) ^ (m - 1)) := by
          conv_lhs => rw [← hm1, pow_succ]
          ring
        have hidx : k + 2 - m = k + 1 - (m - 1) := by omega
        simp only [f, ← neg_smul, hidx]
        congr 1
        rw [hsign]
        linear_combination -((-1 : ℂ) ^ (m - 1)) * hchoose
    rw [Finset.sum_congr rfl hterm]
    have htele : ∀ N, ∑ m ∈ Finset.range (N + 1), (f m - (if m = 0 then 0 else f (m - 1))) = f N := by
      intro N
      induction N with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, ih]
        simp
    rw [htele k]
    simp [f]
  have hzero : tableauMap n k h0 0 = 0 := map_zero _
  exact hP_ne (hinj (hmap_P.trans hzero.symm))
