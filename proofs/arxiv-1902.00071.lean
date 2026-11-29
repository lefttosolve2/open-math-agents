import OMAStatements.S_arxiv_1902_00071
import Mathlib

-- Theorem 2 of arXiv:1902.00071 by double counting. Each batch constant is at most the average of
-- the L j over the batch; summing over the batches of size b through i, the point i is counted
-- C(n-1,b-1) times and every other point C(n-1,b-1) - C(n-2,b-1) times. The ratio of the two
-- counts is (b-1)/(n-1), and L i is at most the maximum.

open Finset

namespace OMA.Proof_arxiv_1902_00071

lemma count_mem {α : Type*} [DecidableEq α] (s : Finset α) (a : α) (ha : a ∈ s) (b : ℕ) :
    ((s.powersetCard b).filter (fun B => a ∈ B)).card + (s.card - 1).choose b
      = s.card.choose b := by
  have h := Finset.card_filter_add_card_filter_not (s := s.powersetCard b)
    (fun B => a ∈ B)
  have h2 : (s.powersetCard b).filter (fun B => ¬ a ∈ B) = (s.erase a).powersetCard b := by
    ext B
    simp only [mem_filter, mem_powersetCard, subset_erase]
    tauto
  rw [h2, card_powersetCard, card_powersetCard, card_erase_of_mem ha] at h
  exact h

end OMA.Proof_arxiv_1902_00071

open OMA.Proof_arxiv_1902_00071 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_00071.main := by
  intro n b hn hb hbn L LB hLB
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  unfold OMA.S_arxiv_1902_00071.expectedSmoothness OMA.S_arxiv_1902_00071.simpleBound
  have e1 : N + 2 - 1 = N + 1 := rfl
  have e2 : k + 1 - 1 = k := rfl
  rw [e1, e2]
  have hc1 : (0 : ℝ) < ((N + 1).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  set c1 : ℝ := ((N + 1).choose k : ℝ) with hc1def
  set Nk : ℝ := (N.choose k : ℝ) with hNkdef
  set T : ℝ := ∑ i, L i with hT
  set M : ℝ := ⨆ i : Fin (N + 2), L i with hM
  have hNk0 : 0 ≤ Nk := Nat.cast_nonneg _
  have hkey : Nk * ((N : ℝ) + 1) = c1 * ((N : ℝ) + 1 - k) := by
    have h := Nat.choose_mul_succ_eq N k
    have hk : k ≤ N + 1 := by omega
    have h' : ((N.choose k * (N + 1) : ℕ) : ℝ) = (((N + 1).choose k * (N + 1 - k) : ℕ) : ℝ) := by
      rw [h]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk] at h'
    push_cast at h'
    exact h'
  have hmain : ∀ i : Fin (N + 2),
      ∑ B ∈ (Finset.univ.powersetCard (k + 1)).filter (fun B => i ∈ B), LB B
        ≤ (1 / ((k : ℝ) + 1)) * ((c1 - Nk) * T + Nk * M) := by
    intro i
    set S := (Finset.univ.powersetCard (k + 1)).filter (fun B : Finset (Fin (N + 2)) => i ∈ B)
      with hS
    have h1 : ∑ B ∈ S, LB B ≤ ∑ B ∈ S, (1 / (((k + 1 : ℕ) : ℝ))) * ∑ j ∈ B, L j :=
      sum_le_sum fun B hB => hLB B (mem_powersetCard.1 (mem_filter.1 hB).1).2
    have h2 : ∑ B ∈ S, ∑ j ∈ B, L j = ∑ j, ((S.filter (fun B => j ∈ B)).card : ℝ) * L j := by
      calc ∑ B ∈ S, ∑ j ∈ B, L j = ∑ B ∈ S, ∑ j, if j ∈ B then L j else 0 := by
            refine sum_congr rfl fun B _ => ?_
            rw [Finset.sum_ite_mem, univ_inter]
        _ = ∑ j, ∑ B ∈ S, if j ∈ B then L j else 0 := sum_comm
        _ = _ := by
            refine sum_congr rfl fun j _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h3 : S.card = (N + 1).choose k := by
      have h := count_mem (Finset.univ : Finset (Fin (N + 2))) i (mem_univ _) (k + 1)
      rw [card_univ, Fintype.card_fin, e1, Nat.choose_succ_succ' (N + 1) k] at h
      exact Nat.add_right_cancel h
    have h3' : S.filter (fun B => i ∈ B) = S := by
      rw [hS, filter_filter]
      simp
    have h4 : ∀ j, j ≠ i → ((S.filter (fun B => j ∈ B)).card : ℝ) = c1 - Nk := by
      intro j hj
      have ha := Finset.card_filter_add_card_filter_not (s := S) (fun B => j ∈ B)
      have hb' : S.filter (fun B => ¬ j ∈ B)
          = ((Finset.univ.erase j).powersetCard (k + 1)).filter (fun B => i ∈ B) := by
        ext B
        simp only [hS, mem_filter, mem_powersetCard, subset_erase]
        tauto
      have hc := count_mem ((Finset.univ : Finset (Fin (N + 2))).erase j) i
        (by simp [Ne.symm hj]) (k + 1)
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, e1,
        Nat.choose_succ_succ' N k] at hc
      rw [hb', h3] at ha
      have hd : (S.filter (fun B => j ∈ B)).card + N.choose k = (N + 1).choose k := by
        have : N + 1 - 1 = N := rfl
        rw [this] at hc
        omega
      have hd' : (((S.filter (fun B => j ∈ B)).card + N.choose k : ℕ) : ℝ)
          = (((N + 1).choose k : ℕ) : ℝ) := by rw [hd]
      push_cast at hd'
      rw [hc1def, hNkdef]
      linarith
    have h5 : ∑ j, ((S.filter (fun B => j ∈ B)).card : ℝ) * L j
        = (c1 - Nk) * T + Nk * L i := by
      have : ∀ j, ((S.filter (fun B => j ∈ B)).card : ℝ) * L j
          = (c1 - Nk) * L j + if j = i then Nk * L i else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj
          rw [h3', h3, if_pos rfl]
          ring
        · rw [h4 j hj, if_neg hj, add_zero]
      rw [sum_congr rfl fun j _ => this j, sum_add_distrib, ← mul_sum, sum_ite_eq' univ i]
      simp [hT]
    have hLi : L i ≤ M := le_ciSup (Finite.bddAbove_range L) i
    rw [← mul_sum, h2, h5] at h1
    push_cast at h1
    refine h1.trans ?_
    have : Nk * L i ≤ Nk * M := mul_le_mul_of_nonneg_left hLi hNk0
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left this (le_of_lt (one_div_pos.2 hk1))
    nlinarith [this]
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have eNk : Nk = c1 * ((N : ℝ) + 1 - k) / ((N : ℝ) + 1) := by
    field_simp
    linarith
  have hsup : (⨆ i : Fin (N + 2),
      ∑ B ∈ (Finset.univ.powersetCard (k + 1)).filter (fun B => i ∈ B), LB B)
        ≤ (1 / ((k : ℝ) + 1)) * ((c1 - Nk) * T + Nk * M) := ciSup_le hmain
  rw [one_div, inv_mul_le_iff₀ hc1]
  refine hsup.trans (le_of_eq ?_)
  rw [eNk]
  push_cast
  rw [show ((N : ℝ) + 2 - 1) = (N : ℝ) + 1 by ring]
  field_simp
  ring
