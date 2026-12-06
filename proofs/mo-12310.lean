import OMAStatements.S_mo_12310
import Mathlib

open OMA.S_mo_12310 Finset Polynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7f562a39709bab0df3141a8f0a91ac3f126eed0/reductions/Erdos114.erdos_114.R1.H2.R1.H2.R1.lean#L300-L322 (via LTS Wiki)
lemma esymm_insert_succ {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℤ)
    {i : ι} (hi : i ∉ s) (k : ℕ) :
    (∑ t ∈ (insert i s).powersetCard (k + 1), ∏ l ∈ t, a l) =
      (∑ t ∈ s.powersetCard (k + 1), ∏ l ∈ t, a l) +
        a i * ∑ t ∈ s.powersetCard k, ∏ l ∈ t, a l := by
  have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert i)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hnot : i ∉ u := fun h => hi ((Finset.mem_powersetCard.mp hu1).1 h)
    rcases Finset.mem_image.mp hu2 with ⟨t, _, rfl⟩
    exact hnot (Finset.mem_insert_self i t)
  rw [Finset.powersetCard_succ_insert hi, show k.succ = k + 1 from rfl,
    Finset.sum_union hdisj, Finset.sum_image, Finset.mul_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have hit : i ∉ t := fun h => hi ((Finset.mem_powersetCard.mp ht).1 h)
    exact Finset.prod_insert hit
  · intro t₁ ht₁ t₂ ht₂ heq
    have hit₁ : i ∉ t₁ := fun h => hi ((Finset.mem_powersetCard.mp ht₁).1 h)
    have hit₂ : i ∉ t₂ := fun h => hi ((Finset.mem_powersetCard.mp ht₂).1 h)
    have h1 := congrArg (fun u : Finset ι => u.erase i) heq
    simpa [Finset.erase_insert hit₁, Finset.erase_insert hit₂] using h1

private lemma coeff_prod_one_add_C_mul_X {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℤ) (k : ℕ) :
    coeff (∏ j ∈ s, (1 + C (f j) * X)) k = ∑ T ∈ s.powersetCard k, ∏ j ∈ T, f j := by
  induction s using Finset.induction generalizing k with
  | empty =>
    simp only [prod_empty, coeff_one]
    cases k with
    | zero => simp
    | succ n =>
      have hempty : (∅ : Finset ι).powersetCard (n + 1) = ∅ := by
        ext t
        simp only [mem_powersetCard, subset_empty, notMem_empty, iff_false, not_and]
        rintro rfl
        simp
      simp [hempty]
  | @insert a s ha ih =>
    rw [prod_insert ha]
    have hmul : (1 + C (f a) * X) * (∏ j ∈ s, (1 + C (f j) * X)) =
        (∏ j ∈ s, (1 + C (f j) * X)) + C (f a) * (X * ∏ j ∈ s, (1 + C (f j) * X)) := by ring
    rw [hmul]
    cases k with
    | zero =>
      simp only [coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero,
        powersetCard_zero, sum_singleton, prod_empty]
      simpa [powersetCard_zero] using ih 0
    | succ k =>
      simp only [coeff_add, coeff_C_mul, coeff_X_mul, ih, esymm_insert_succ s f ha k]

private lemma neg_one_pow_eq_ite_mod (d : ℕ) :
    (-1 : ℤ) ^ d = if d % 2 = 1 then -1 else 1 := by
  rw [← Nat.div_add_mod d 2, pow_add, pow_mul]
  norm_num
  rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp [h]

private lemma prod_neg_one_pow {ι : Type*} [DecidableEq ι] (T : Finset ι) (g : ι → ℕ) :
    ∏ j ∈ T, (-1 : ℤ) ^ g j = (-1 : ℤ) ^ (∑ j ∈ T, g j) := by
  induction T using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, pow_add]

theorem OMA.solution : type_of% @OMA.S_mo_12310.main := by
  intro L R _ _ _ adj m
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  set k := m - S.card
  set O := oddColumns adj S
  let f : R → ℤ := fun j => (-1 : ℤ) ^ degreeInto adj S j
  have hpoly : ∏ j ∈ (univ : Finset R), (1 + C (f j) * X) =
      (1 - X) ^ O.card * (1 + X) ^ (Fintype.card R - O.card) := by
    rw [← prod_sdiff (subset_univ O), mul_comm]
    have hO : ∏ j ∈ O, (1 + C (f j) * X) = (1 - X) ^ O.card := by
      calc ∏ j ∈ O, (1 + C (f j) * X)
          = ∏ _j ∈ O, (1 - X) := by
              refine prod_congr rfl fun j hj => ?_
              have hodd : degreeInto adj S j % 2 = 1 := (mem_filter.mp hj).2
              have hfj : f j = -1 := by simp [f, neg_one_pow_eq_ite_mod, hodd]
              simp [hfj, sub_eq_add_neg]
        _ = (1 - X) ^ O.card := prod_const _
    have hE : ∏ j ∈ univ \ O, (1 + C (f j) * X) = (1 + X) ^ (Fintype.card R - O.card) := by
      have hcard : (univ \ O).card + O.card = (univ : Finset R).card := by
        rw [← card_union_of_disjoint disjoint_sdiff_self_left,
          sdiff_union_of_subset (subset_univ O)]
      have hcard_eq : (univ \ O).card = Fintype.card R - O.card := by
        rw [card_univ] at hcard
        omega
      calc ∏ j ∈ univ \ O, (1 + C (f j) * X)
          = ∏ _j ∈ univ \ O, (1 + X) := by
              refine prod_congr rfl fun j hj => ?_
              have hnot : ¬ degreeInto adj S j % 2 = 1 := by
                intro hodd
                exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ j, hodd⟩)
              have hfj : f j = 1 := by simp [f, neg_one_pow_eq_ite_mod, hnot]
              simp [hfj]
        _ = (1 + X) ^ (univ \ O).card := prod_const _
        _ = (1 + X) ^ (Fintype.card R - O.card) := by rw [hcard_eq]
    rw [hO, hE]
  have hcoeff : coeff ((1 - X) ^ O.card * (1 + X) ^ (Fintype.card R - O.card)) k =
      ∑ T ∈ (univ : Finset R).powersetCard k, (-1 : ℤ) ^ (∑ j ∈ T, degreeInto adj S j) := by
    rw [← hpoly, coeff_prod_one_add_C_mul_X]
    refine sum_congr rfl fun T _ => ?_
    exact prod_neg_one_pow T (degreeInto adj S)
  dsimp only
  rw [hcoeff]
  have hcard_choose : ((univ : Finset R).powersetCard k).card = Nat.choose (Fintype.card R) k := by
    rw [card_powersetCard, card_univ]
  have hsum_odd : 2 * (oddCount adj S k : ℤ) =
      ∑ T ∈ (univ : Finset R).powersetCard k,
        ((1 : ℤ) - (-1 : ℤ) ^ (∑ j ∈ T, degreeInto adj S j)) := by
    have hite : ∀ T : Finset R,
        (1 : ℤ) - (-1 : ℤ) ^ (∑ j ∈ T, degreeInto adj S j) =
          if (∑ j ∈ T, degreeInto adj S j) % 2 = 1 then 2 else 0 := by
      intro T
      rw [neg_one_pow_eq_ite_mod]
      split_ifs <;> norm_num
    simp_rw [hite, sum_ite, sum_const, nsmul_eq_mul, mul_zero, add_zero, oddCount]
    push_cast
    ring
  rw [hsum_odd, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hcard_choose]
