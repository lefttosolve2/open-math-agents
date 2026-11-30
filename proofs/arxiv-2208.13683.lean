import OMAStatements.S_arxiv_2208_13683

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_13683.main := by
  intro m n R _ q t
  have hpow : ∀ {α : Type} [DecidableEq α] (s : Finset α) (c : R),
      ∑ L ∈ s.powerset, c ^ L.card = (1 + c) ^ s.card := by
    intro α _ s c
    rw [Finset.sum_powerset, show (1 : R) + c = c + 1 from add_comm 1 c, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_powersetCard, nsmul_eq_mul, one_pow, mul_one]
    ring
  have hc : ∀ (A : Finset (Fin m)) (B : Finset (Fin n)),
      (OMA.S_arxiv_2208_13683.unused A B).card = m - A.card + (n - B.card) := by
    intro A B
    rw [OMA.S_arxiv_2208_13683.unused, Finset.card_disjSum,
      Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_sdiff_of_subset (Finset.subset_univ B),
      Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
  simp only [OMA.S_arxiv_2208_13683.hTriangle]
  have hstep : ∀ (A : Finset (Fin m)) (B : Finset (Fin n)),
      (if A.card = B.card then
          q ^ A.card * ∑ L ∈ (OMA.S_arxiv_2208_13683.unused A B).powerset, (q * t) ^ L.card
        else 0)
      = if A.card = B.card then q ^ A.card * (1 + q * t) ^ (m + n - 2 * A.card) else 0 := by
    intro A B
    by_cases h : A.card = B.card
    · have hAm : A.card ≤ m := by
        have hle := Finset.card_le_univ A
        rwa [Fintype.card_fin] at hle
      have hBn : B.card ≤ n := by
        have hle := Finset.card_le_univ B
        rwa [Fintype.card_fin] at hle
      rw [if_pos h, if_pos h, hpow (OMA.S_arxiv_2208_13683.unused A B) (q * t), hc A B, h]
      have hexp : m - B.card + (n - B.card) = m + n - 2 * B.card := by omega
      rw [hexp]
    · rw [if_neg h, if_neg h]
  rw [Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => hstep A B]
  -- inner sum over B: only B with B.card = A.card contribute
  have hinner : ∀ (A : Finset (Fin m)),
      ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
        (if A.card = B.card then q ^ A.card * (1 + q * t) ^ (m + n - 2 * A.card) else 0)
      = (n.choose A.card : R) * (q ^ A.card * (1 + q * t) ^ (m + n - 2 * A.card)) := by
    intro A
    rw [← Finset.sum_filter]
    have hfil : ((Finset.univ : Finset (Fin n)).powerset).filter (fun B => A.card = B.card)
        = (Finset.univ : Finset (Fin n)).powersetCard A.card := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
        Finset.subset_univ, and_true, true_and]
      exact eq_comm
    rw [hfil, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun A _ => hinner A]
  -- outer sum over A grouped by card
  rw [Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  have hgrp : ∀ a ∈ Finset.range (m + 1),
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard a,
        (n.choose A.card : R) * (q ^ A.card * (1 + q * t) ^ (m + n - 2 * A.card))
      = (m.choose a : R) * ((n.choose a : R) * (q ^ a * (1 + q * t) ^ (m + n - 2 * a))) := by
    intro a _
    have hpt : ∀ A ∈ (Finset.univ : Finset (Fin m)).powersetCard a,
        (n.choose A.card : R) * (q ^ A.card * (1 + q * t) ^ (m + n - 2 * A.card))
          = (n.choose a : R) * (q ^ a * (1 + q * t) ^ (m + n - 2 * a)) := by
      intro A hA
      rw [(Finset.mem_powersetCard.mp hA).2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hgrp]
  have hsub : Finset.range (min m n + 1) ⊆ Finset.range (m + 1) := by
    intro a ha
    simp only [Finset.mem_range] at ha ⊢
    omega
  have hzero : ∀ a ∈ Finset.range (m + 1), a ∉ Finset.range (min m n + 1) →
      (m.choose a : R) * ((n.choose a : R) * (q ^ a * (1 + q * t) ^ (m + n - 2 * a))) = 0 := by
    intro a ha hane
    simp only [Finset.mem_range] at ha hane
    rcases (by omega : m < a ∨ n < a) with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; simp
    · rw [Nat.choose_eq_zero_of_lt h]; simp
  rw [← Finset.sum_subset hsub hzero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 : R) + q * t = q * t + 1 from add_comm 1 (q * t)]
  ring
