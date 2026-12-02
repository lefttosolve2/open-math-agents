import OMAStatements.S_arxiv_2208_13683

open OMA.S_arxiv_2208_13683
open scoped BigOperators

private theorem subset_weights {V R : Type} [CommSemiring R] (S : Finset V) (z : R) :
    (∑ T ∈ S.powerset, z ^ T.card) = (z + 1) ^ S.card := by
  rw [Finset.sum_powerset_apply_card, add_pow]
  simp only [one_pow, mul_one, nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_13683.main := by
  intro m n R _ q t
  let weight (a : ℕ) := q ^ a * (q * t + 1) ^ (m + n - 2 * a)
  have hcard (A : Finset (Fin m)) (B : Finset (Fin n)) (h : A.card = B.card) :
      (unused A B).card = m + n - 2 * A.card := by
    have ha : A.card ≤ m := by simpa using Finset.card_le_univ A
    have hb : B.card ≤ n := by simpa using Finset.card_le_univ B
    simp only [unused, Finset.card_disjSum, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  have inner_sum (A : Finset (Fin m)) :
      (∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
        if A.card = B.card then
          q ^ A.card * ∑ L ∈ (unused A B).powerset, (q * t) ^ L.card
        else 0) = n.choose A.card • weight A.card := by
    calc
      _ = ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard A.card, weight A.card := by
        rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro B _
        by_cases h : A.card = B.card
        · rw [if_pos h, if_pos h.symm, subset_weights, hcard A B h]
        · rw [if_neg h, if_neg (Ne.symm h)]
      _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard]; simp
  unfold hTriangle
  simp_rw [inner_sum]
  rw [Finset.sum_powerset_apply_card (fun a : ℕ => n.choose a • weight a)]
  simp only [Finset.card_univ, Fintype.card_fin]
  calc
    _ = ∑ a ∈ Finset.range (min m n + 1), m.choose a • n.choose a • weight a := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro a ha hmin
      simp only [Finset.mem_range] at ha hmin
      have hn : n < a := by omega
      simp [Nat.choose_eq_zero_of_lt hn]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [nsmul_eq_mul, weight]
      ac_rfl
