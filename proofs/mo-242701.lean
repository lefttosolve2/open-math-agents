import OMAStatements.S_mo_242701

namespace OMA.P_mo_242701

private lemma int_cast_abs_eq_natAbs {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (z : ℤ) : |(z : R)| = (z.natAbs : R) := by
  cases z with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natAbs_natCast]
    exact abs_of_nonneg (Nat.cast_nonneg k)
  | negSucc k =>
    simp only [Int.cast_negSucc, Int.natAbs_negSucc, Nat.cast_succ]
    rw [abs_neg, abs_of_nonneg (by positivity : (0 : R) ≤ (k : R) + 1)]

private lemma eval₂_eq_sum_range_int {R : Type} [CommRing R]
    (a : R) (P : Polynomial ℤ) :
    Polynomial.eval₂ (Int.castRingHom R) a P =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : R) * a ^ i := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))) ?_
  intro i _ hi
  have h0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
  simp [h0]

private lemma eval₂_comp_X_pow {R : Type} [CommRing R]
    (a : R) (d : ℕ) (P : Polynomial ℤ) :
    Polynomial.eval₂ (Int.castRingHom R) a (P.comp (Polynomial.X ^ d)) =
      Polynomial.eval₂ (Int.castRingHom R) (a ^ d) P := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
    Polynomial.eval₂_X_pow]

private lemma nonstd_transcendental {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : R) (hnonstd : ∀ n : ℕ, (n : R) < a)
    (P : Polynomial ℤ) (hP : Polynomial.eval₂ (Int.castRingHom R) a P = 0) : P = 0 := by
  by_cases hP0 : P = 0
  · exact hP0
  · exfalso
    have ha0 : (0 : R) < a := by simpa using hnonstd 0
    have ha1 : (1 : R) < a := by simpa using hnonstd 1
    have hlead_ne : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    rw [eval₂_eq_sum_range_int] at hP
    cases hn : P.natDegree with
    | zero =>
      rw [hn] at hP hlead_ne
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one] at hP
      have hcast : (P.coeff 0 : R) = ((0 : ℤ) : R) := by simpa using hP
      exact hlead_ne (Int.cast_injective hcast)
    | succ m =>
      rw [hn, Finset.sum_range_succ] at hP
      rw [hn] at hlead_ne
      set S : R := ∑ i ∈ Finset.range (m + 1), (P.coeff i : R) * a ^ i
      have htop_eq : (P.coeff (m + 1) : R) * a ^ (m + 1) = -S := eq_neg_of_add_eq_zero_right hP
      have habs_top : |(P.coeff (m + 1) : R) * a ^ (m + 1)| = |S| := by
        rw [htop_eq, abs_neg]
      have hnatAbs_pos : 1 ≤ (P.coeff (m + 1)).natAbs :=
        Nat.succ_le_of_lt (Int.natAbs_pos.mpr hlead_ne)
      have htop_ge : a ^ (m + 1) ≤ |(P.coeff (m + 1) : R) * a ^ (m + 1)| := by
        rw [abs_mul, int_cast_abs_eq_natAbs, abs_of_pos (pow_pos ha0 (m + 1))]
        have h1 : (1 : R) ≤ ((P.coeff (m + 1)).natAbs : R) := by exact_mod_cast hnatAbs_pos
        calc a ^ (m + 1) = 1 * a ^ (m + 1) := (one_mul _).symm
          _ ≤ ((P.coeff (m + 1)).natAbs : R) * a ^ (m + 1) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg ha0.le (m + 1))
      set K : ℕ := ∑ i ∈ Finset.range (m + 1), (P.coeff i).natAbs
      have hS_le : |S| ≤ (K : R) * a ^ m := by
        calc |S|
            ≤ ∑ i ∈ Finset.range (m + 1), |(P.coeff i : R) * a ^ i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range (m + 1), ((P.coeff i).natAbs : R) * a ^ m := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [abs_mul, int_cast_abs_eq_natAbs, abs_of_pos (pow_pos ha0 i)]
              have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ ha1.le hi_le) (Nat.cast_nonneg _)
          _ = (K : R) * a ^ m := by
              rw [← Finset.sum_mul, Nat.cast_sum]
      have hK_lt : (K : R) * a ^ m < a ^ (m + 1) := by
        rw [pow_succ']
        exact mul_lt_mul_of_pos_right (hnonstd K) (pow_pos ha0 m)
      have hlt : a ^ (m + 1) < a ^ (m + 1) :=
        lt_of_le_of_lt (htop_ge.trans (habs_top ▸ hS_le)) hK_lt
      exact lt_irrefl _ hlt

private lemma coeff_one_comp_X_pow {d : ℕ} (hd : 2 ≤ d) (P : Polynomial ℤ) :
    (P.comp (Polynomial.X ^ d)).coeff 1 = 0 := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [← pow_mul, Polynomial.coeff_C_mul_X_pow]
  have hne : d * e ≠ 1 := by
    cases e with
    | zero => simp
    | succ e' =>
      have : 2 ≤ d * (e' + 1) := by
        calc 2 ≤ d := hd
          _ = d * 1 := (mul_one d).symm
          _ ≤ d * (e' + 1) := Nat.mul_le_mul_left d (Nat.succ_pos e')
      omega
  rw [if_neg hne.symm]

private lemma submodel_construction {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hdisc : ∀ x : R, 0 < x → 1 ≤ x)
    (a : R) (hnonstd : ∀ n : ℕ, (n : R) < a)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ M' : Set R,
      (∀ x ∈ M', 0 ≤ x) ∧
      0 ∈ M' ∧ 1 ∈ M' ∧
      (∀ x ∈ M', ∀ y ∈ M', x + y ∈ M' ∧ x * y ∈ M') ∧
      (∀ x ∈ M', ∀ y ∈ M', x ≤ y → ∃ z ∈ M', x + z = y) ∧
      (∀ x ∈ M', x = 0 ∨ ∃ y ∈ M', y + 1 = x) ∧
      (∀ n : ℕ, (n : R) ∈ M') ∧
      a ∉ M' ∧
      (∃ b ∈ M', a < b) := by
  let S : Subring R := (Polynomial.eval₂RingHom (Int.castRingHom R) (a ^ d)).range
  let M' : Set R := {x : R | x ∈ S ∧ 0 ≤ x}
  refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hx.2
  · exact ⟨S.zero_mem, le_rfl⟩
  · exact ⟨S.one_mem, zero_le_one⟩
  · intro x hx y hy
    exact ⟨⟨S.add_mem hx.1 hy.1, add_nonneg hx.2 hy.2⟩,
      ⟨S.mul_mem hx.1 hy.1, mul_nonneg hx.2 hy.2⟩⟩
  · intro x hx y hy hxy
    refine ⟨y - x, ⟨S.sub_mem hy.1 hx.1, sub_nonneg.mpr hxy⟩, add_sub_cancel x y⟩
  · intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hpos
    · exact Or.inl rfl
    · refine Or.inr ⟨x - 1, ⟨S.sub_mem hx.1 S.one_mem, sub_nonneg.mpr (hdisc x hpos)⟩,
        sub_add_cancel x 1⟩
  · intro n
    refine ⟨⟨Polynomial.C (n : ℤ), ?_⟩, Nat.cast_nonneg n⟩
    simp
  · intro ha
    rcases ha.1 with ⟨P, hPa⟩
    let Q : Polynomial ℤ := P.comp (Polynomial.X ^ d) - Polynomial.X
    have hQa : Polynomial.eval₂ (Int.castRingHom R) a Q = 0 := by
      change Polynomial.eval₂ (Int.castRingHom R) a (P.comp (Polynomial.X ^ d) - Polynomial.X) = 0
      rw [Polynomial.eval₂_sub, eval₂_comp_X_pow, Polynomial.eval₂_X]
      change Polynomial.eval₂RingHom (Int.castRingHom R) (a ^ d) P - a = 0
      rw [hPa, sub_self]
    have hQ0 : Q = 0 := nonstd_transcendental a hnonstd Q hQa
    have hcomp : P.comp (Polynomial.X ^ d) = Polynomial.X := sub_eq_zero.mp hQ0
    have hc1 : (P.comp (Polynomial.X ^ d)).coeff 1 = (Polynomial.X : Polynomial ℤ).coeff 1 :=
      congrArg (fun f : Polynomial ℤ => f.coeff 1) hcomp
    rw [coeff_one_comp_X_pow hd P, Polynomial.coeff_X_one] at hc1
    exact zero_ne_one hc1
  · have ha0 : (0 : R) < a := by simpa using hnonstd 0
    have ha1 : (1 : R) < a := by simpa using hnonstd 1
    have hmem : a ^ d ∈ M' := by
      refine ⟨⟨Polynomial.X, ?_⟩, pow_nonneg ha0.le d⟩
      simp
    refine ⟨a ^ d, hmem, ?_⟩
    have h1lt : 1 < d := Nat.lt_of_lt_of_le one_lt_two hd
    calc a = a ^ 1 := (pow_one a).symm
      _ < a ^ d := pow_lt_pow_right₀ ha1 h1lt

end OMA.P_mo_242701

theorem OMA.solution : type_of% @OMA.S_mo_242701.main :=
  ⟨OMA.P_mo_242701.nonstd_transcendental, OMA.P_mo_242701.submodel_construction⟩
