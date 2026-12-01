import OMAStatements.S_mo_353659

open MvPolynomial

namespace OMA.P_mo_353659

private noncomputable def e0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
private noncomputable def e1 : Fin 2 →₀ ℕ := Finsupp.single 1 1

private noncomputable def mon (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma mon_apply_zero (a b : ℕ) : mon a b 0 = a := by
  simp [mon, Finsupp.single_apply]

private lemma mon_apply_one (a b : ℕ) : mon a b 1 = b := by
  simp [mon, Finsupp.single_apply]

private lemma mon_add_e0 (a b : ℕ) : mon a b + e0 = mon (a + 1) b := by
  ext i
  fin_cases i <;> simp [mon, e0, Finsupp.single_apply]

private lemma mon_add_e1 (a b : ℕ) : mon a b + e1 = mon a (b + 1) := by
  ext i
  fin_cases i <;> simp [mon, e1, Finsupp.single_apply]

private lemma mon_zero : mon 0 0 = 0 := by
  simp [mon]

private lemma mon_eq_zero_iff (a b : ℕ) : mon a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h
    have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp [mon_apply_zero, mon_apply_one] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    exact mon_zero

private lemma coeff_pderiv_mon_zero (a b : ℕ) (p : OMA.S_mo_353659.Poly 2) :
    coeff (mon a b) (pderiv (0 : Fin 2) p) = ((a + 1 : ℕ) : ℚ) * coeff (mon (a + 1) b) p := by
  rw [coeff_pderiv, mon_apply_zero, mul_comm, Nat.cast_add, Nat.cast_one]
  congr 1
  rw [← mon_add_e0]
  rfl

private lemma coeff_pderiv_mon_one (a b : ℕ) (p : OMA.S_mo_353659.Poly 2) :
    coeff (mon a b) (pderiv (1 : Fin 2) p) = ((b + 1 : ℕ) : ℚ) * coeff (mon a (b + 1)) p := by
  rw [coeff_pderiv, mon_apply_one, mul_comm, Nat.cast_add, Nat.cast_one]
  congr 1
  rw [← mon_add_e1]
  rfl

private lemma intervalDeriv_00 (p : OMA.S_mo_353659.Poly 2) :
    OMA.S_mo_353659.intervalDeriv (0 : Fin 2) 0 p = pderiv 0 p := by
  unfold OMA.S_mo_353659.intervalDeriv
  have hset : Finset.univ.filter (fun k : Fin 2 => (0 : Fin 2) ≤ k ∧ k ≤ 0) = {0} := by decide
  rw [hset, Finset.sum_singleton]

private lemma intervalDeriv_01 (p : OMA.S_mo_353659.Poly 2) :
    OMA.S_mo_353659.intervalDeriv (0 : Fin 2) 1 p = pderiv 0 p + pderiv 1 p := by
  unfold OMA.S_mo_353659.intervalDeriv
  have hset : Finset.univ.filter (fun k : Fin 2 => (0 : Fin 2) ≤ k ∧ k ≤ 1) = {0, 1} := by decide
  rw [hset, Finset.sum_pair (by decide)]

private lemma intervalDeriv_11 (p : OMA.S_mo_353659.Poly 2) :
    OMA.S_mo_353659.intervalDeriv (1 : Fin 2) 1 p = pderiv 1 p := by
  unfold OMA.S_mo_353659.intervalDeriv
  have hset : Finset.univ.filter (fun k : Fin 2 => (1 : Fin 2) ≤ k ∧ k ≤ 1) = {1} := by decide
  rw [hset, Finset.sum_singleton]

private lemma applyD_fin2 (p : OMA.S_mo_353659.Poly 2) :
    OMA.S_mo_353659.applyD p =
      pderiv 1 (pderiv 1
        (pderiv 0 (pderiv 0 (pderiv 0 (pderiv 0 p)) + pderiv 1 (pderiv 0 (pderiv 0 p))) +
         pderiv 1 (pderiv 0 (pderiv 0 (pderiv 0 p)) + pderiv 1 (pderiv 0 (pderiv 0 p))))) := by
  unfold OMA.S_mo_353659.applyD
  have hr : List.finRange 2 = [0, 1] := by decide
  rw [hr]
  simp only [List.foldl_cons, List.foldl_nil]
  have hf0 : List.filter (fun j : Fin 2 => decide ((0 : Fin 2) ≤ j)) [0, 1] = [0, 1] := by decide
  have hf1 : List.filter (fun j : Fin 2 => decide ((1 : Fin 2) ≤ j)) [0, 1] = [1] := by decide
  rw [hf0, hf1]
  simp only [List.foldl_cons, List.foldl_nil, intervalDeriv_00, intervalDeriv_01, intervalDeriv_11]

private lemma constantCoeff_applyD (p : OMA.S_mo_353659.Poly 2) :
    constantCoeff (OMA.S_mo_353659.applyD p) =
      48 * coeff (mon 4 2) p + 72 * coeff (mon 3 3) p + 48 * coeff (mon 2 4) p := by
  rw [constantCoeff_eq, ← mon_zero, applyD_fin2]
  simp only [coeff_pderiv_mon_one, coeff_pderiv_mon_zero, map_add, coeff_add]
  norm_num
  ring

private lemma coeff_X0_mul (a b : ℕ) (p : OMA.S_mo_353659.Poly 2) :
    coeff (mon a b) (X (0 : Fin 2) * p) = if 1 ≤ a then coeff (mon (a - 1) b) p else 0 := by
  rw [mul_comm, coeff_mul_X']
  by_cases ha : 1 ≤ a
  · have hsub : mon a b - Finsupp.single (0 : Fin 2) 1 = mon (a - 1) b := by
      ext i; fin_cases i <;> simp [mon_apply_zero, mon_apply_one]
    have hne : (mon a b) 0 ≠ 0 := by rw [mon_apply_zero]; omega
    simp [ha, hne, hsub]
  · have h0 : (mon a b) 0 = 0 := by rw [mon_apply_zero]; omega
    simp [ha, h0]

private lemma coeff_X1_mul (a b : ℕ) (p : OMA.S_mo_353659.Poly 2) :
    coeff (mon a b) (X (1 : Fin 2) * p) = if 1 ≤ b then coeff (mon a (b - 1)) p else 0 := by
  rw [mul_comm, coeff_mul_X']
  by_cases hb : 1 ≤ b
  · have hsub : mon a b - Finsupp.single (1 : Fin 2) 1 = mon a (b - 1) := by
      ext i; fin_cases i <;> simp [mon_apply_zero, mon_apply_one]
    have hne : (mon a b) 1 ≠ 0 := by rw [mon_apply_one]; omega
    simp [hb, hne, hsub]
  · have h0 : (mon a b) 1 = 0 := by rw [mon_apply_one]; omega
    simp [hb, h0]

private def cProd : ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, 0, a, b => if a = 0 ∧ b = 0 then 1 else 0
  | m + 1, k, a, b =>
      (if 1 ≤ a then 2 * cProd m k (a - 1) b else 0) -
      (if 1 ≤ b then cProd m k a (b - 1) else 0)
  | 0, k + 1, a, b =>
      (if 1 ≤ b then 2 * cProd 0 k a (b - 1) else 0) -
      (if 1 ≤ a then cProd 0 k (a - 1) b else 0)

private lemma coeff_sub' (d : Fin 2 →₀ ℕ) (p q : OMA.S_mo_353659.Poly 2) :
    coeff d (p - q) = coeff d p - coeff d q :=
  (lcoeff ℚ d).map_sub p q

private lemma coeff_L_prod (m k a b : ℕ) :
    coeff (mon a b)
      ((2 * X (0 : Fin 2) - X 1 : OMA.S_mo_353659.Poly 2) ^ m *
       (2 * X (1 : Fin 2) - X 0 : OMA.S_mo_353659.Poly 2) ^ k) =
      cProd m k a b := by
  induction m generalizing a b with
  | zero =>
    simp only [pow_zero, one_mul]
    induction k generalizing a b with
    | zero =>
      simp only [pow_zero, coeff_one, cProd]
      by_cases h : a = 0 ∧ b = 0
      · simp [h, mon_zero]
      · have hne : mon a b ≠ 0 := mt (mon_eq_zero_iff a b).mp h
        simp [h, hne.symm]
    | succ k ih =>
      rw [pow_succ', sub_mul, coeff_sub']
      rw [show (2 * X 1 : OMA.S_mo_353659.Poly 2) * (2 * X 1 - X 0) ^ k =
            C 2 * (X 1 * (2 * X 1 - X 0) ^ k) by rw [map_ofNat, mul_assoc]]
      rw [coeff_C_mul, coeff_X1_mul, coeff_X0_mul]
      simp only [cProd, ih]
      split_ifs <;> ring
  | succ m ih =>
    rw [pow_succ', mul_assoc, sub_mul, coeff_sub']
    rw [show (2 * X 0 : OMA.S_mo_353659.Poly 2) *
          ((2 * X 0 - X 1) ^ m * (2 * X 1 - X 0) ^ k) =
          C 2 * (X 0 * ((2 * X 0 - X 1) ^ m * (2 * X 1 - X 0) ^ k)) by rw [map_ofNat, mul_assoc]]
    rw [coeff_C_mul, coeff_X0_mul, coeff_X1_mul]
    simp only [cProd, ih]
    split_ifs <;> ring

private lemma linearForm_0 :
    OMA.S_mo_353659.linearForm (0 : Fin 2) = 2 * X 0 - X 1 := by
  unfold OMA.S_mo_353659.linearForm
  have hset : Finset.univ.filter (fun j : Fin 2 => j.val + 1 = (0 : Fin 2).val ∨ (0 : Fin 2).val + 1 = j.val) = {1} := by
    decide
  rw [hset, Finset.sum_singleton]

private lemma linearForm_1 :
    OMA.S_mo_353659.linearForm (1 : Fin 2) = 2 * X 1 - X 0 := by
  unfold OMA.S_mo_353659.linearForm
  have hset : Finset.univ.filter (fun j : Fin 2 => j.val + 1 = (1 : Fin 2).val ∨ (1 : Fin 2).val + 1 = j.val) = {0} := by
    decide
  rw [hset, Finset.sum_singleton]

private def facCoeff (shift m : ℕ) : ℚ :=
  (3 : ℚ) ^ (m + shift) / ((m + shift).factorial : ℚ)

private lemma coeff_prod_factors (s0 s1 a b : ℕ) :
    coeff (mon a b) (OMA.S_mo_353659.factor (0 : Fin 2) s0 * OMA.S_mo_353659.factor (1 : Fin 2) s1) =
      ((List.range 7).map fun m =>
        ((List.range 7).map fun k => facCoeff s0 m * facCoeff s1 k * cProd m k a b).sum).sum := by
  have hsum7 : ∀ f : ℕ → ℚ, (∑ m ∈ Finset.range 7, f m) = ((List.range 7).map f).sum := by
    intro f
    simp [Finset.sum_range_succ, List.range_succ]
    ring
  rw [← hsum7]
  simp_rw [← hsum7]
  unfold OMA.S_mo_353659.factor
  rw [linearForm_0, linearForm_1]
  have h7 : 2 * (2 + 1) + 1 = 7 := by norm_num
  have h3_0 : ((((0 + 1) * (2 - 0) + 1 : ℕ) : ℚ)) = 3 := by norm_num
  have h3_1 : ((((1 + 1) * (2 - 1) + 1 : ℕ) : ℚ)) = 3 := by norm_num
  simp only [Fin.val_zero, Fin.val_one, h7, h3_0]
  rw [Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmul :
      C ((3 : ℚ) ^ (m + s0) / ↑(m + s0).factorial) * (2 * X (0 : Fin 2) - X 1) ^ m *
        (C ((3 : ℚ) ^ (k + s1) / ↑(k + s1).factorial) * (2 * X (1 : Fin 2) - X 0) ^ k) =
      C (facCoeff s0 m * facCoeff s1 k) *
        ((2 * X (0 : Fin 2) - X 1) ^ m * (2 * X (1 : Fin 2) - X 0) ^ k) := by
    rw [map_mul]
    simp only [facCoeff]
    ring
  rw [hmul, coeff_C_mul, coeff_L_prod]

private def evalD (s0 s1 : ℕ) : ℚ :=
  48 * ((List.range 7).map fun m =>
    ((List.range 7).map fun k => facCoeff s0 m * facCoeff s1 k * cProd m k 4 2).sum).sum +
  72 * ((List.range 7).map fun m =>
    ((List.range 7).map fun k => facCoeff s0 m * facCoeff s1 k * cProd m k 3 3).sum).sum +
  48 * ((List.range 7).map fun m =>
    ((List.range 7).map fun k => facCoeff s0 m * facCoeff s1 k * cProd m k 2 4).sum).sum

private lemma evalD_eq : evalD 1 1 = evalD 2 1 := by
  unfold evalD
  simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.map_append,
    List.sum_nil, List.sum_cons, List.sum_append, facCoeff, cProd, Nat.factorial]
  norm_num

private lemma counterexample_eq_zero :
    constantCoeff (OMA.S_mo_353659.applyD
      ((∏ i : Fin 2, OMA.S_mo_353659.factor i 1) -
        ∏ i : Fin 2, OMA.S_mo_353659.factor i (if i = 0 then 2 else 1))) = 0 := by
  rw [constantCoeff_applyD]
  simp only [Fin.prod_univ_two, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, coeff_sub']
  rw [coeff_prod_factors, coeff_prod_factors, coeff_prod_factors,
      coeff_prod_factors, coeff_prod_factors, coeff_prod_factors]
  have h := evalD_eq
  unfold evalD at h
  linarith

end OMA.P_mo_353659

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353659.main) := by
  intro h
  have hpos := h 2 (le_refl 2) 0
  rw [OMA.P_mo_353659.counterexample_eq_zero] at hpos
  exact lt_irrefl 0 hpos
