import OMAStatements.S_arxiv_2006_10209
import Mathlib

theorem altB_aux (N : ℕ) (hN : N ≠ 0) :
    ∑ m ∈ Finset.range (N + 2), ((-1 : ℤ) ^ m * ((N + 1).choose m : ℤ) * m) = 0 := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero]
  have : ∀ m ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ (m + 1) * ((N + 1).choose (m + 1) : ℤ) * ((m + 1 : ℕ) : ℤ) =
        -((N + 1 : ℤ) * ((-1) ^ m * (N.choose m : ℤ))) := by
    intro m _
    have h := Nat.add_one_mul_choose_eq N m
    have h' : ((N + 1).choose (m + 1) : ℤ) * ((m + 1 : ℕ) : ℤ) = (N + 1 : ℤ) * N.choose m := by
      exact_mod_cast h.symm
    rw [pow_succ, mul_assoc, h']
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Int.alternating_sum_range_choose_of_ne hN, mul_zero, neg_zero]

theorem altB (n : ℕ) (hn : 2 ≤ n) :
    ∑ m ∈ Finset.range (n + 1), ((-1 : ℤ) ^ m * (n.choose m : ℤ) * m) = 0 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  exact altB_aux N (by omega)

theorem perJ {R : Type} [CommRing R] {α : Type} [DecidableEq α] (J : Finset α)
    (hJ : 2 ≤ J.card) (xJ G H : R) :
    ∑ I ∈ J.powerset.filter (fun I => I.Nonempty),
        (-1 : R) ^ (J.card - I.card) * xJ * (G - (I.card : R) * H) =
      -((-1 : R) ^ J.card * xJ * G) := by
  set n := J.card with hn
  have hsign : ∀ m, m ≤ n → (-1 : R) ^ (n - m) = (-1) ^ n * (-1) ^ m := by
    intro m hm
    have h1 : (-1 : R) ^ n = (-1) ^ (n - m) * (-1) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [h1, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  have hall : ∑ I ∈ J.powerset, (-1 : R) ^ (n - I.card) * xJ * (G - (I.card : R) * H) = 0 := by
    rw [Finset.sum_powerset_apply_card (fun m => (-1 : R) ^ (n - m) * xJ * (G - (m : R) * H))]
    calc ∑ m ∈ Finset.range (n + 1), n.choose m • ((-1 : R) ^ (n - m) * xJ * (G - (m : R) * H))
        = ∑ m ∈ Finset.range (n + 1), (((-1 : R) ^ n * xJ * G) * ((((-1 : ℤ) ^ m * (n.choose m : ℤ)) : ℤ) : R)
            - ((-1 : R) ^ n * xJ * H) * ((((-1 : ℤ) ^ m * (n.choose m : ℤ) * m) : ℤ) : R)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm' : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
          rw [nsmul_eq_mul, hsign m hm']
          push_cast
          ring
      _ = ((-1 : R) ^ n * xJ * G) * (((∑ m ∈ Finset.range (n + 1), ((-1 : ℤ) ^ m * (n.choose m : ℤ))) : ℤ) : R)
            - ((-1 : R) ^ n * xJ * H) * (((∑ m ∈ Finset.range (n + 1), ((-1 : ℤ) ^ m * (n.choose m : ℤ) * m)) : ℤ) : R) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          push_cast
          rfl
      _ = 0 := by
          rw [Int.alternating_sum_range_choose_of_ne (by omega), altB n hJ]
          simp
  have hsplit := Finset.sum_filter_add_sum_filter_not J.powerset (fun I => I.Nonempty)
    (fun I => (-1 : R) ^ (n - I.card) * xJ * (G - (I.card : R) * H))
  have hempty : J.powerset.filter (fun I => ¬ I.Nonempty) = {∅} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
      Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨Finset.empty_subset _, rfl⟩
  rw [hempty, Finset.sum_singleton, hall] at hsplit
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, Nat.sub_zero] at hsplit
  rw [eq_neg_iff_add_eq_zero]
  exact hsplit

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10209.main := by
  intro R _ c i x g h
  classical
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.univ.filter (fun J : Finset (Fin c) => 2 ≤ J.card))
    (s' := fun J => J.powerset.filter (fun I => I.Nonempty))]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hJ2 : 2 ≤ J.card := (Finset.mem_filter.1 hJ).2
    exact (perJ J hJ2 (x J) _ _).symm
  · intro I J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    tauto
