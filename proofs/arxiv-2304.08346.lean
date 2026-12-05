import OMAStatements.S_arxiv_2304_08346
import Mathlib

open Finset in
theorem OMA.aux_ge4 (n : ℕ) (hn4 : 4 ≤ n) (k : Fin n → ℝ) (hS1 : ∑ i, k i = 0) :
    (∑ i, k i ^ 4) - (((n : ℝ)^2 - 3 * n + 3) / ((n : ℝ) * (n - 1))) * (∑ i, k i ^ 2)^2 ≤ 0 ∧
    ((∑ i, k i ^ 4) - (((n : ℝ)^2 - 3 * n + 3) / ((n : ℝ) * (n - 1))) * (∑ i, k i ^ 2)^2 = 0 ↔
      ∃ i : Fin n, ∃ c : ℝ, ∀ j : Fin n, j ≠ i → k j = c) := by
  have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0 : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := (by linarith : (0 : ℝ) < (n : ℝ) - 1).ne'
  have hN2 : (n : ℝ) - 2 ≠ 0 := (by linarith : (0 : ℝ) < (n : ℝ) - 2).ne'
  obtain ⟨S2, hS2⟩ : ∃ S2 : ℝ, ∑ x, k x ^ 2 = S2 := ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ S3 : ℝ, ∑ x, k x ^ 3 = S3 := ⟨_, rfl⟩
  obtain ⟨S4, hS4⟩ : ∃ S4 : ℝ, ∑ x, k x ^ 4 = S4 := ⟨_, rfl⟩
  rw [hS2, hS4]
  obtain ⟨q, hq⟩ : ∃ q : Fin n → Fin n → ℝ, ∀ i j, q i j =
      (2 * (n : ℝ) - 4) * S2 - (2 * (n : ℝ) - 2) * (k i ^ 2 + k j ^ 2) - 4 * (k i * k j) :=
    ⟨_, fun _ _ => rfl⟩
  have hlin : ∀ c0 c1 c2 c3 c4 : ℝ,
      ∑ j, (c0 + c1 * k j + c2 * k j ^ 2 + c3 * k j ^ 3 + c4 * k j ^ 4) =
        c0 * n + c2 * S2 + c3 * S3 + c4 * S4 := by
    intro c0 c1 c2 c3 c4
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hS1, hS2, hS3, hS4]
    ring
  have hW : ∑ i, ∑ j, (k i - k j) ^ 2 * q i j =
      4 * ((n : ℝ) ^ 2 - 3 * n + 3) * S2 ^ 2 - 4 * n * ((n : ℝ) - 1) * S4 := by
    have inner : ∀ i, ∑ j, (k i - k j) ^ 2 * q i j =
        ((2 * (n : ℝ) - 4) * S2 * S2 - (2 * (n : ℝ) - 2) * S4)
          + ((2 * (2 * (n : ℝ) - 2) - 4) * S3) * k i
          + ((2 * (n : ℝ) - 4) * S2 * n + (8 - 2 * (2 * (n : ℝ) - 2)) * S2) * k i ^ 2
          + 0 * k i ^ 3
          + (-(2 * (n : ℝ) - 2) * n) * k i ^ 4 := by
      intro i
      have hp : ∀ j, (k i - k j) ^ 2 * q i j =
          ((2 * (n : ℝ) - 4) * S2 * k i ^ 2 - (2 * (n : ℝ) - 2) * k i ^ 4)
          + ((2 * (2 * (n : ℝ) - 2) - 4) * k i ^ 3 - 2 * ((2 * (n : ℝ) - 4) * S2) * k i) * k j
          + ((8 - 2 * (2 * (n : ℝ) - 2)) * k i ^ 2 + (2 * (n : ℝ) - 4) * S2) * k j ^ 2
          + ((2 * (2 * (n : ℝ) - 2) - 4) * k i) * k j ^ 3
          + (-(2 * (n : ℝ) - 2)) * k j ^ 4 := by
        intro j
        rw [hq]
        ring
      rw [sum_congr rfl (fun j _ => hp j), hlin]
      ring
    rw [sum_congr rfl (fun i _ => inner i), hlin]
    ring
  have hqs : ∀ i j, i ≠ j → q i j = 2 * ((n : ℝ) - 2) *
      ∑ l ∈ (univ.erase i).erase j, (k l + (k i + k j) / ((n : ℝ) - 2)) ^ 2 := by
    intro i j hij
    have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
    have t1 : ∑ l ∈ (univ.erase i).erase j, k l = -k i - k j := by
      rw [sum_erase_eq_sub hj, sum_erase_eq_sub (mem_univ i), hS1]
      ring
    have t2 : ∑ l ∈ (univ.erase i).erase j, k l ^ 2 = S2 - k i ^ 2 - k j ^ 2 := by
      rw [sum_erase_eq_sub hj, sum_erase_eq_sub (mem_univ i), hS2]
    have t3 : (((univ.erase i).erase j).card : ℝ) = (n : ℝ) - 2 := by
      rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      have h2 : n - 1 - 1 = n - 2 := by omega
      rw [h2, Nat.cast_sub (by omega)]
      norm_num
    have e : ∀ m : ℝ, ∑ l ∈ (univ.erase i).erase j, (k l + m) ^ 2 =
        ∑ l ∈ (univ.erase i).erase j, k l ^ 2 + 2 * m * ∑ l ∈ (univ.erase i).erase j, k l
          + (((univ.erase i).erase j).card : ℝ) * m ^ 2 := by
      intro m
      simp only [add_sq, sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul]
      ring
    rw [hq, e, t1, t2, t3]
    field_simp
    ring
  have hterm : ∀ i j, 0 ≤ (k i - k j) ^ 2 * q i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp
    · rw [hqs i j hij]
      exact mul_nonneg (sq_nonneg _)
        (mul_nonneg (by linarith) (sum_nonneg fun l _ => sq_nonneg _))
  have hD : 0 ≤ 4 * ((n : ℝ) ^ 2 - 3 * n + 3) * S2 ^ 2 - 4 * n * ((n : ℝ) - 1) * S4 := by
    rw [← hW]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => hterm i j
  have hinv : S4 - (((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1))) * S2 ^ 2 =
      -(4 * ((n : ℝ) ^ 2 - 3 * n + 3) * S2 ^ 2 - 4 * n * ((n : ℝ) - 1) * S4)
        / (4 * ((n : ℝ) * ((n : ℝ) - 1))) := by
    field_simp
    ring
  have hpos : 0 < 4 * ((n : ℝ) * ((n : ℝ) - 1)) := by nlinarith
  have hiff : (4 * ((n : ℝ) ^ 2 - 3 * n + 3) * S2 ^ 2 - 4 * n * ((n : ℝ) - 1) * S4 = 0) ↔
      ∃ i : Fin n, ∃ c : ℝ, ∀ j : Fin n, j ≠ i → k j = c := by
    constructor
    · intro hD0
      have hall : ∀ i j, (k i - k j) ^ 2 * q i j = 0 := by
        intro i j
        have h1 := (sum_eq_zero_iff_of_nonneg
          (fun i _ => sum_nonneg fun j _ => hterm i j)).1 (hW.trans hD0) i (mem_univ i)
        exact (sum_eq_zero_iff_of_nonneg (fun j _ => hterm i j)).1 h1 j (mem_univ j)
      have hrest : ∀ i j, k i ≠ k j → ∀ l, l ≠ i → l ≠ j →
          k l = -((k i + k j) / ((n : ℝ) - 2)) := by
        intro i j hne l hli hlj
        have hij : i ≠ j := fun h => hne (by rw [h])
        have hq0 : q i j = 0 := by
          rcases mul_eq_zero.1 (hall i j) with h | h
          · exact absurd (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h)) hne
          · exact h
        rw [hqs i j hij] at hq0
        have hs0 : ∑ l ∈ (univ.erase i).erase j, (k l + (k i + k j) / ((n : ℝ) - 2)) ^ 2 = 0 := by
          rcases mul_eq_zero.1 hq0 with h | h
          · exfalso
            rcases mul_eq_zero.1 h with h | h
            · norm_num at h
            · exact hN2 h
          · exact h
        have h3 := (sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg _)).1 hs0 l
          (mem_erase.2 ⟨hlj, mem_erase.2 ⟨hli, mem_univ l⟩⟩)
        have h4 := (pow_eq_zero_iff two_ne_zero).1 h3
        linarith
      by_cases hc : ∀ i j, k i = k j
      · exact ⟨⟨0, by omega⟩, k ⟨0, by omega⟩, fun j _ => hc j _⟩
      · push_neg at hc
        obtain ⟨i, j, hne⟩ := hc
        have hij : i ≠ j := fun h => hne (by rw [h])
        by_cases hi : k i = -((k i + k j) / ((n : ℝ) - 2))
        · refine ⟨j, -((k i + k j) / ((n : ℝ) - 2)), fun l hl => ?_⟩
          by_cases hli : l = i
          · rw [hli]
            exact hi
          · exact hrest i j hne l hli hl
        · refine ⟨i, -((k i + k j) / ((n : ℝ) - 2)), fun l hl => ?_⟩
          by_cases hlj : l = j
          · rw [hlj]
            obtain ⟨l0, -, hl0⟩ := exists_mem_notMem_of_card_lt_card (s := {i, j}) (t := univ)
              (by rw [card_univ, Fintype.card_fin]; exact lt_of_le_of_lt card_le_two (by omega))
            obtain ⟨l1, -, hl1⟩ := exists_mem_notMem_of_card_lt_card (s := {i, j, l0}) (t := univ)
              (by rw [card_univ, Fintype.card_fin]; exact lt_of_le_of_lt card_le_three (by omega))
            simp only [mem_insert, mem_singleton, not_or] at hl0 hl1
            have h0 := hrest i j hne l0 hl0.1 hl0.2
            have h1 := hrest i j hne l1 hl1.1 hl1.2.1
            have hne' : k i ≠ k l0 := by rw [h0]; exact hi
            have h2 := hrest i l0 hne' l1 hl1.1 hl1.2.2
            have h3 := hrest i l0 hne' j hij.symm (Ne.symm hl0.2)
            exact h3.trans (h2.symm.trans h1)
          · exact hrest i j hne l hl hlj
    · rintro ⟨i, c, h⟩
      have hsum : ∀ f : ℝ → ℝ, ∑ j, f (k j) = f (k i) + ((n : ℝ) - 1) * f c := by
        intro f
        rw [← add_sum_erase univ _ (mem_univ i)]
        have hcg : ∀ j ∈ univ.erase i, f (k j) = f c := fun j hj => by
          rw [h j (ne_of_mem_erase hj)]
        rw [sum_congr rfl hcg, sum_const, card_erase_of_mem (mem_univ i), card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have e1 : ∑ j, k j = k i + ((n : ℝ) - 1) * c := hsum (fun x => x)
      have e2 : ∑ j, k j ^ 2 = k i ^ 2 + ((n : ℝ) - 1) * c ^ 2 := hsum (fun x => x ^ 2)
      have e4 : ∑ j, k j ^ 4 = k i ^ 4 + ((n : ℝ) - 1) * c ^ 4 := hsum (fun x => x ^ 4)
      rw [hS1] at e1
      rw [hS2] at e2
      rw [hS4] at e4
      have hki : k i = -(((n : ℝ) - 1) * c) := by linarith
      rw [e2, e4, hki]
      ring
  rw [hinv]
  refine ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith), ?_⟩
  rw [← hiff, div_eq_zero_iff, neg_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exfalso
      linarith
  · intro h
    exact Or.inl h

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_08346.main := by
  intro n hn k hk
  rcases eq_or_ne n 3 with rfl | hn3
  · have hinv : OMA.S_arxiv_2304_08346.invariant k =
        -6 * ((k 0 - k 1) * (k 1 - k 2) * (k 2 - k 0)) ^ 2 := by
      unfold OMA.S_arxiv_2304_08346.invariant
      rw [if_pos rfl]
      simp only [Fin.sum_univ_three]
      ring
    rw [hinv]
    refine ⟨by nlinarith [sq_nonneg ((k 0 - k 1) * (k 1 - k 2) * (k 2 - k 0))], ?_⟩
    constructor
    · intro h
      have h' : (k 0 - k 1) * (k 1 - k 2) * (k 2 - k 0) = 0 := by
        have h2 : ((k 0 - k 1) * (k 1 - k 2) * (k 2 - k 0)) ^ 2 = 0 := by linarith
        exact (pow_eq_zero_iff two_ne_zero).1 h2
      rcases mul_eq_zero.1 h' with h1 | h1
      · rcases mul_eq_zero.1 h1 with h2 | h2
        · refine ⟨2, k 0, ?_⟩
          intro j hj
          fin_cases j
          · rfl
          · exact (sub_eq_zero.1 h2).symm
          · exact absurd rfl hj
        · refine ⟨0, k 1, ?_⟩
          intro j hj
          fin_cases j
          · exact absurd rfl hj
          · rfl
          · exact (sub_eq_zero.1 h2).symm
      · refine ⟨1, k 2, ?_⟩
        intro j hj
        fin_cases j
        · exact (sub_eq_zero.1 h1).symm
        · exact absurd rfl hj
        · rfl
    · rintro ⟨i, c, h⟩
      fin_cases i
      · have h1 := h 1 (by decide)
        have h2 := h 2 (by decide)
        rw [h1, h2]
        ring
      · have h0 := h 0 (by decide)
        have h2 := h 2 (by decide)
        rw [h0, h2]
        ring
      · have h0 := h 0 (by decide)
        have h1 := h 1 (by decide)
        rw [h0, h1]
        ring
  · have hn4 : 4 ≤ n := by omega
    have h := OMA.aux_ge4 n hn4 k hk
    unfold OMA.S_arxiv_2304_08346.invariant
    rw [if_neg hn3]
    exact h
