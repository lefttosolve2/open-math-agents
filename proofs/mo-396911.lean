import OMAStatements.S_mo_396911

namespace OMA.P_mo_396911

open OMA.S_mo_396911 Finset
open scoped BigOperators

private lemma cosh_le_exp_sq_half (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have h1 := Real.cosh_le_exp_half_sq x
  rwa [show x ^ 2 / 2 = x ^ 2 / 2 from rfl]

private lemma sum_signs_exp_le {m : ℕ} (c : Fin m → ℝ) :
    (∑ s : Fin m → Bool, Real.exp (∑ j : Fin m, c j * (if s j then (1 : ℝ) else -1))) ≤
      (2 : ℝ) ^ m * Real.exp ((∑ j : Fin m, c j ^ 2) / 2) := by
  have hprod : (∑ s : Fin m → Bool, Real.exp (∑ j : Fin m, c j * (if s j then (1 : ℝ) else -1))) =
      ∏ j : Fin m, (Real.exp (c j) + Real.exp (-c j)) := by
    have h1 : ∀ s : Fin m → Bool,
        Real.exp (∑ j : Fin m, c j * (if s j then (1 : ℝ) else -1)) =
        ∏ j : Fin m, Real.exp (c j * (if s j then (1 : ℝ) else -1)) :=
      fun s => Real.exp_sum _ _
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (j : Fin m) (b : Bool) => Real.exp (c j * if b then 1 else -1))]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp
  rw [hprod]
  have h2m : (2 : ℝ) ^ m * Real.exp ((∑ j : Fin m, c j ^ 2) / 2) =
      ∏ j : Fin m, (2 * Real.exp (c j ^ 2 / 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.sum_div]
  rw [h2m]
  refine Finset.prod_le_prod (fun j _ => by positivity) fun j _ => ?_
  have hcosh : Real.exp (c j) + Real.exp (-c j) = 2 * Real.cosh (c j) := by
    rw [Real.cosh_eq]; ring
  rw [hcosh]
  exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq (c j)) (by norm_num)

theorem solution : type_of% @OMA.S_mo_396911.main := by
  intro K hK
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * K * Real.log 2)
  let m : ℕ := max 1 (N ^ 2 + 1)
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hsqrt_gt : 2 * K * Real.log 2 < Real.sqrt (m : ℝ) := by
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h1 : (N : ℝ) < Real.sqrt (m : ℝ) := by
      rw [Real.lt_sqrt hN_nonneg]
      have hle : N ^ 2 + 1 ≤ m := le_max_right _ _
      have hcast : ((N ^ 2 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hle
      push_cast at hcast
      linarith
    linarith
  let y : Bool → (Fin m → Bool) → Bool × Fin m → ℝ :=
    fun b s i => if i.1 = b then (if s i.2 then 1 else -1) else 0
  let w : Bool × Fin m → ℝ :=
    fun i => if i.1 = false then 1 / Real.sqrt (m : ℝ) else 0
  refine ⟨m, hm_pos, y, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 0 ≤ w i
    intro i
    dsimp only [w]
    split_ifs <;> positivity
  · -- ∑ i, (w i)^2 = 1
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [w, ite_true, Bool.true_eq_false, ite_false, zero_pow (by norm_num : 2 ≠ 0),
      Finset.sum_const_zero, zero_add, div_pow, one_pow, Real.sq_sqrt hm_real.le,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_real.ne']
  · -- ∀ i, mean (fun b s => y b s i) = 0
    intro ⟨bi, j⟩
    have hsum0 : ∀ b : Bool, (∑ s : Fin m → Bool, y b s (bi, j)) = 0 := by
      intro b
      by_cases hbi : bi = b
      · subst hbi
        have hneg : (∑ s : Fin m → Bool, y bi s (bi, j)) =
            -(∑ s : Fin m → Bool, y bi s (bi, j)) := by
          let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
            Equiv.piCongrRight fun k => if k = j then Equiv.boolNot else Equiv.refl Bool
          rw [← Finset.sum_neg_distrib]
          refine Fintype.sum_equiv flip _ _ fun s => ?_
          have hflip : flip s j = !(s j) := by simp [flip]
          dsimp only [y]
          rw [if_pos rfl, if_pos rfl, hflip]
          cases s j <;> norm_num
        linarith
      · exact Finset.sum_eq_zero fun s _ => by simp [y, hbi]
    dsimp only [mean]
    rw [hsum0 false, hsum0 true]
    ring
  · -- ∀ b s, ∑ i, (y b s i)^2 = m
    intro b s
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;>
    · simp only [y, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
        zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, add_zero, zero_add]
      have h1 : ∀ j : Fin m, (if s j then (1 : ℝ) else -1) ^ 2 = 1 := fun j => by
        cases s j <;> norm_num
      simp [h1]
  · -- Sub-Gaussianity
    intro v t
    have hblock : ∀ b : Bool,
        (∑ s : Fin m → Bool, Real.exp (t * ∑ i, v i * y b s i)) ≤
          (2 : ℝ) ^ m * Real.exp (t ^ 2 * (∑ i, (v i) ^ 2) / 2) := by
      intro b
      have hinner : ∀ s : Fin m → Bool,
          t * ∑ i, v i * y b s i = ∑ j : Fin m, (t * v (b, j)) * (if s j then (1 : ℝ) else -1) := by
        intro s
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        cases b <;>
        · simp only [y, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, mul_zero,
            Finset.sum_const_zero, add_zero, zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hinner]
      refine (sum_signs_exp_le (fun j => t * v (b, j))).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      have hsq : ∑ j : Fin m, (t * v (b, j)) ^ 2 = t ^ 2 * ∑ j : Fin m, (v (b, j)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsq]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases b
      · linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin m))) fun j _ => sq_nonneg (v (true, j))]
      · linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin m))) fun j _ => sq_nonneg (v (false, j))]
    dsimp only [mean]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * 2 ^ m)]
    have h0 := hblock false
    have h1 := hblock true
    linarith
  · -- 2 < mean (...)
    have hsq_mean : ∀ i : Bool × Fin m, mean (fun b' s' => (y b' s' i) ^ 2) = 1 / 2 := by
      intro ⟨bi, j⟩
      dsimp only [mean]
      have hsq_val : ∀ b : Bool, (∑ s : Fin m → Bool, (y b s (bi, j)) ^ 2) =
          if bi = b then (2 : ℝ) ^ m else 0 := by
        intro b
        by_cases hbi : bi = b
        · rw [if_pos hbi]
          have h1 : ∀ s : Fin m → Bool, (y b s (bi, j)) ^ 2 = 1 := fun s => by
            dsimp only [y]; rw [if_pos hbi]; cases s j <;> norm_num
          simp [h1]
        · rw [if_neg hbi]
          exact Finset.sum_eq_zero fun s _ => by simp [y, hbi]
      rw [hsq_val false, hsq_val true]
      cases bi <;> simp <;> field_simp
    have hval_abs : ∀ b s,
        |∑ i, w i * ((y b s i) ^ 2 - mean (fun b' s' => (y b' s' i) ^ 2))| =
          Real.sqrt (m : ℝ) / 2 := by
      intro b s
      simp_rw [hsq_mean]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [w, ite_true, Bool.true_eq_false, ite_false, zero_mul, Finset.sum_const_zero, zero_add]
      cases b
      · have h1 : ∀ j : Fin m, (y false s (false, j)) ^ 2 = 1 := fun j => by
          dsimp only [y]; simp only [ite_true]; cases s j <;> norm_num
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have heq : (m : ℝ) * (1 / Real.sqrt (m : ℝ) * (1 - 1 / 2)) = Real.sqrt (m : ℝ) / 2 := by
          have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_real.le
          have hne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_real).ne'
          field_simp [hne]
          linarith
        rw [heq, abs_of_pos (by positivity)]
      · have h1 : ∀ j : Fin m, (y true s (false, j)) ^ 2 = 0 := fun j => by
          simp [y]
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have heq : (m : ℝ) * (1 / Real.sqrt (m : ℝ) * (0 - 1 / 2)) = -(Real.sqrt (m : ℝ) / 2) := by
          have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_real.le
          have hne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_real).ne'
          field_simp [hne]
          linarith
        rw [heq, abs_neg, abs_of_pos (by positivity)]
    have hmean_eq : mean (fun b s =>
        Real.exp (|∑ i, w i * ((y b s i) ^ 2 - mean (fun b' s' => (y b' s' i) ^ 2))| / K)) =
        Real.exp (Real.sqrt (m : ℝ) / 2 / K) := by
      simp_rw [hval_abs]
      dsimp only [mean]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hne : (2 : ℝ) * (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [hmean_eq]
    have hlog : Real.log 2 < Real.sqrt (m : ℝ) / 2 / K := by
      rw [div_div, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)]
      linarith
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ < Real.exp (Real.sqrt (m : ℝ) / 2 / K) := Real.exp_lt_exp.mpr hlog

end OMA.P_mo_396911

theorem OMA.solution : type_of% @OMA.S_mo_396911.main :=
  OMA.P_mo_396911.solution
