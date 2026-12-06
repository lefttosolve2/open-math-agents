import OMAStatements.S_mo_12310

open Finset Polynomial OMA.S_mo_12310

private lemma count_choices {L R : Type} [Fintype R] [DecidableEq R]
    (adj : L → R → Bool) (S : Finset L) (k : ℕ) :
    let o := (oddColumns adj S).card
    2 * (oddCount adj S k : ℤ) = (Nat.choose (Fintype.card R) k : ℤ) -
      coeff (((1 - X) ^ o * (1 + X) ^ (Fintype.card R - o)) : ℤ[X]) k := by
  dsimp only
  let s : Finset R := univ
  let O := oddColumns adj S
  let d := degreeInto adj S
  let sign (j : R) : ℤ := (-1) ^ d j
  let w (j : R) : ℤ[X] := C (sign j) * X
  have factor : (∏ j ∈ s, (w j + 1)) =
      (1 - X) ^ O.card * (1 + X) ^ (Fintype.card R - O.card) := by
    have hc : (s.filter fun j => ¬d j % 2 = 1).card = Fintype.card R - O.card := by
      have h := card_filter_add_card_filter_not (s := s) (fun j => d j % 2 = 1)
      change O.card + _ = s.card at h
      have hR : s.card = Fintype.card R := card_univ
      omega
    rw [← prod_filter_mul_prod_filter_not s (fun j => d j % 2 = 1)]
    congr 1
    · change (∏ j ∈ O, (w j + 1)) = (1 - X) ^ O.card
      rw [← prod_const]
      apply prod_congr rfl
      intro j hj
      have h : d j % 2 = 1 := (mem_filter.mp hj).2
      have e : d j = 2 * (d j / 2) + 1 := by omega
      have signEq : sign j = -1 := by
        change (-1 : ℤ) ^ d j = -1
        rw [e, pow_succ, pow_mul]
        norm_num
      simp [w, signEq, sub_eq_add_neg, add_comm]
    · rw [← hc, ← prod_const]
      apply prod_congr rfl
      intro j hj
      have h : d j % 2 ≠ 1 := (mem_filter.mp hj).2
      have e : d j = 2 * (d j / 2) := by omega
      have signEq : sign j = 1 := by
        change (-1 : ℤ) ^ d j = 1
        rw [e, pow_mul]
        norm_num
      simp [w, signEq, add_comm]
  have expansion :
      (∏ j ∈ s, (w j + 1)) =
      ∑ T ∈ s.powerset, C ((-1 : ℤ) ^ (∑ j ∈ T, d j)) * X ^ T.card := by
    rw [Finset.prod_add]
    refine sum_congr rfl fun T _ => ?_
    simp only [prod_const_one, mul_one, w, prod_mul_distrib, prod_const, ← map_prod, sign,
      ← Finset.prod_pow_eq_pow_sum]
  have coeffExpansion :
      coeff (((1 - X) ^ O.card * (1 + X) ^ (Fintype.card R - O.card)) : ℤ[X]) k =
        ∑ T ∈ s.powersetCard k, (-1 : ℤ) ^ (∑ j ∈ T, d j) := by
    rw [← factor, expansion, finsetSum_coeff, powersetCard_eq_filter, sum_filter]
    apply sum_congr rfl
    intro T _
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_zero, mul_one, eq_comm]
  rw [coeffExpansion]
  let t := s.powersetCard k
  have hc : (Nat.choose (Fintype.card R) k : ℤ) = (t.card : ℤ) := by
    simp [t, s, card_powersetCard]
  rw [hc, card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib]
  have ho : oddCount adj S k = (t.filter (fun T => (∑ j ∈ T, d j) % 2 = 1)).card := rfl
  rw [ho, card_eq_sum_ones, Nat.cast_sum, sum_filter, mul_sum]
  apply sum_congr rfl
  intro T _
  let b := ∑ j ∈ T, d j
  change (2 : ℤ) * (if b % 2 = 1 then (1 : ℤ) else 0) = 1 - (-1 : ℤ)^b
  by_cases h : b % 2 = 1
  · have e : b = 2 * (b / 2) + 1 := by omega
    simp only [if_pos h]
    conv_rhs => rw [e, pow_succ, pow_mul]
    norm_num
  · have e : b = 2 * (b / 2) := by omega
    simp only [if_neg h]
    conv_rhs => rw [e, pow_mul]
    norm_num


theorem OMA.solution : type_of% @OMA.S_mo_12310.main := by
  intro L R _ _ _ adj m
  rw [mul_sum]
  exact sum_congr rfl fun S _ => count_choices adj S (m - S.card)
