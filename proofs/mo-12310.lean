import OMAStatements.S_mo_12310

namespace OMA.P_mo_12310

open OMA.S_mo_12310 Finset Polynomial
open scoped BigOperators

private lemma prod_one_add_mul_X {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℤ) :
    (∏ j ∈ s, ((1 : ℤ[X]) + C (c j) * X)) =
      ∑ T ∈ s.powerset, C (∏ j ∈ T, c j) * X ^ T.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [add_mul, one_mul, Finset.mul_sum, Finset.sum_image]
      · congr 1
        refine Finset.sum_congr rfl fun T hT => ?_
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        rw [Finset.prod_insert haT, Finset.card_insert_of_notMem haT, map_mul, pow_succ]
        ring
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha1 : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
        have ha2 : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
        have := congrArg (fun U => U.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro U hU1 hU2
      rcases Finset.mem_image.mp hU2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self a T))

private lemma sum_deg_mod_two {L R : Type} [Fintype R] [DecidableEq R]
    (adj : L → R → Bool) (S : Finset L) (T : Finset R) :
    (∑ j ∈ T, degreeInto adj S j) % 2 = (T ∩ oddColumns adj S).card % 2 := by
  have h1 : (∑ j ∈ T, degreeInto adj S j) % 2 =
      (∑ j ∈ T, degreeInto adj S j % 2) % 2 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a U ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      omega
  rw [h1]
  have h2 : (∑ j ∈ T, degreeInto adj S j % 2) = (T ∩ oddColumns adj S).card := by
    have hrew : (∑ j ∈ T, degreeInto adj S j % 2) =
        ∑ j ∈ T, if j ∈ oddColumns adj S then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [oddColumns, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : degreeInto adj S j % 2 < 2 := Nat.mod_lt _ (by norm_num)
      split_ifs with h
      · exact h
      · omega
    rw [hrew, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
  rw [h2]

theorem solution : type_of% @OMA.S_mo_12310.main := by
  intro L R _ _ _ adj m
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  dsimp only
  set O : Finset R := oddColumns adj S
  set o : ℕ := O.card
  set k : ℕ := m - S.card
  let c : R → ℤ := fun j => if j ∈ O then -1 else 1
  have hpoly : ((1 - X) ^ o * (1 + X) ^ (Fintype.card R - o) : ℤ[X]) =
      ∏ j : R, ((1 : ℤ[X]) + C (c j) * X) := by
    have hsplit : (Finset.univ : Finset R) = O ∪ (Finset.univ \ O) := by
      ext j
      simp
    have hdisj : Disjoint O (Finset.univ \ O) := disjoint_sdiff_self_right
    have hcard_compl : (Finset.univ \ O).card = Fintype.card R - o := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    conv_rhs => rw [hsplit, Finset.prod_union hdisj]
    have hO : (∏ j ∈ O, ((1 : ℤ[X]) + C (c j) * X)) = (1 - X) ^ o := by
      have : ∀ j ∈ O, ((1 : ℤ[X]) + C (c j) * X) = 1 - X := fun j hj => by
        simp [c, hj, sub_eq_add_neg]
      rw [Finset.prod_congr rfl this, Finset.prod_const]
    have hE : (∏ j ∈ Finset.univ \ O, ((1 : ℤ[X]) + C (c j) * X)) =
        (1 + X) ^ (Fintype.card R - o) := by
      have : ∀ j ∈ Finset.univ \ O, ((1 : ℤ[X]) + C (c j) * X) = 1 + X := fun j hj => by
        have hnot : j ∉ O := (Finset.mem_sdiff.mp hj).2
        simp [c, hnot]
      rw [Finset.prod_congr rfl this, Finset.prod_const, hcard_compl]
    rw [hO, hE]
  have hcoeff : coeff (((1 - X) ^ o * (1 + X) ^ (Fintype.card R - o)) : ℤ[X]) k =
      ∑ T ∈ (Finset.univ : Finset R).powersetCard k, (∏ j ∈ T, c j) := by
    rw [hpoly, prod_one_add_mul_X, Polynomial.finsetSum_coeff]
    have hterm : ∀ T ∈ (Finset.univ : Finset R).powerset,
        coeff (C (∏ j ∈ T, c j) * X ^ T.card) k =
          if T.card = k then ∏ j ∈ T, c j else 0 := by
      intro T _
      rw [coeff_C_mul, coeff_X_pow]
      by_cases h : T.card = k
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    congr 1
    ext T
    simp [Finset.mem_powersetCard]
  have hprod_sign : ∀ T : Finset R,
      (∏ j ∈ T, c j) = if (∑ j ∈ T, degreeInto adj S j) % 2 = 1 then -1 else 1 := by
    intro T
    have hprod1 : (∏ j ∈ T, c j) = (-1 : ℤ) ^ (T ∩ O).card := by
      have hsplit : T = (T ∩ O) ∪ (T \ O) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hdisj : Disjoint (T ∩ O) (T \ O) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
      conv_lhs => rw [hsplit, Finset.prod_union hdisj]
      have h1 : ∏ j ∈ T ∩ O, c j = (-1 : ℤ) ^ (T ∩ O).card := by
        have : ∀ j ∈ T ∩ O, c j = -1 := fun j hj => if_pos (Finset.mem_inter.mp hj).2
        rw [Finset.prod_congr rfl this, Finset.prod_const]
      have h2 : ∏ j ∈ T \ O, c j = 1 := by
        have : ∀ j ∈ T \ O, c j = 1 := fun j hj => if_neg (Finset.mem_sdiff.mp hj).2
        rw [Finset.prod_congr rfl this, Finset.prod_const_one]
      rw [h1, h2, mul_one]
    rw [hprod1, sum_deg_mod_two adj S T]
    change (-1 : ℤ) ^ (T ∩ O).card = if (T ∩ O).card % 2 = 1 then -1 else 1
    rcases Nat.even_or_odd (T ∩ O).card with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hmod : (T ∩ O).card % 2 ≠ 1 := by omega
      rw [if_neg hmod, hr, ← two_mul, pow_mul]
      norm_num
    · have hmod : (T ∩ O).card % 2 = 1 := by omega
      rw [if_pos hmod, hr, pow_add, pow_mul]
      norm_num
  have hchoose : (Nat.choose (Fintype.card R) k : ℤ) =
      ∑ _T ∈ (Finset.univ : Finset R).powersetCard k, (1 : ℤ) := by
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hchoose, hcoeff, ← Finset.sum_sub_distrib]
  have hrew : (∑ T ∈ (Finset.univ : Finset R).powersetCard k, ((1 : ℤ) - ∏ j ∈ T, c j)) =
      ∑ T ∈ (Finset.univ : Finset R).powersetCard k,
        if (∑ j ∈ T, degreeInto adj S j) % 2 = 1 then (2 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [hprod_sign T]
    split_ifs <;> ring
  rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold oddCount
  ring

end OMA.P_mo_12310

theorem OMA.solution : type_of% @OMA.S_mo_12310.main :=
  OMA.P_mo_12310.solution
