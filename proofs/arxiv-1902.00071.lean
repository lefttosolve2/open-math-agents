import OMAStatements.S_arxiv_1902_00071
import Mathlib

theorem OMA.cnt_aux_1902 (n k : ℕ) (T : Finset (Fin n)) (hT : T.card ≤ k) :
    ((Finset.univ.powersetCard k).filter (fun B => T ⊆ B)).card =
      (n - T.card).choose (k - T.card) := by
  classical
  have h : ((Finset.univ.powersetCard k).filter (fun B => T ⊆ B)).card =
      ((Finset.univ \ T).powersetCard (k - T.card)).card := by
    apply Finset.card_nbij' (fun B => B \ T) (fun U => U ∪ T)
    · intro B hB
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hB
      simp only [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (le_refl _), ?_⟩
      rw [Finset.card_sdiff_of_subset hB.2, hB.1]
    · intro U hU
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hU
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      refine ⟨?_, Finset.subset_union_right⟩
      have hd : Disjoint U T := by
        rw [Finset.disjoint_left]
        intro x hx hxT
        have := hU.1 hx
        simp [hxT] at this
      rw [Finset.card_union_of_disjoint hd, hU.2]
      omega
    · intro B hB
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hB
      simp only
      exact Finset.sdiff_union_of_subset hB.2
    · intro U hU
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hU
      simp only
      rw [Finset.union_sdiff_right]
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
      intro x hx hxT
      have := hU.1 hx
      simp [hxT] at this
  rw [h, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin]
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_00071.main := by
  classical
  intro n b hn hb1 hbn L LB hLB
  set N : ℕ := (n - 1).choose (b - 1) with hNdef
  set M : ℕ := if 2 ≤ b then (n - 2).choose (b - 2) else 0 with hMdef
  have hNpos : 0 < N := Nat.choose_pos (by omega)
  have hMN : (M : ℝ) * ((n : ℝ) - 1) = (N : ℝ) * ((b : ℝ) - 1) := by
    by_cases h2 : 2 ≤ b
    · have key := Nat.add_one_mul_choose_eq (n - 2) (b - 2)
      have e1 : n - 2 + 1 = n - 1 := by omega
      have e2 : b - 2 + 1 = b - 1 := by omega
      rw [e1, e2] at key
      have hM : M = (n - 2).choose (b - 2) := by simp [hMdef, h2]
      rw [hM]
      have hc : (((n - 1) * (n - 2).choose (b - 2) : ℕ) : ℝ) = (((n - 1).choose (b - 1) * (b - 1) : ℕ) : ℝ) := by
        rw [key]
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ b)] at hc
      rw [hNdef]
      linarith
    · have hb : b = 1 := by omega
      have hM : M = 0 := by simp [hMdef, h2]
      rw [hM, hb]
      simp
  -- counting
  have hcount : ∀ i j : Fin n,
      (((((Finset.univ.powersetCard b).filter (fun B => i ∈ B)).filter (fun B => j ∈ B)).card : ℕ) : ℝ)
        = (M : ℝ) + (if j = i then ((N : ℝ) - M) else 0) := by
    intro i j
    by_cases hji : j = i
    · subst hji
      simp only [if_true]
      have : (((Finset.univ.powersetCard b).filter (fun B => j ∈ B)).filter (fun B => j ∈ B))
          = (Finset.univ.powersetCard b).filter (fun B => {j} ⊆ B) := by
        rw [Finset.filter_filter]
        apply Finset.filter_congr
        intro B _
        simp
      rw [this, OMA.cnt_aux_1902 n b {j} (by simp; omega)]
      simp [hNdef]
    · simp only [hji, if_false, add_zero]
      have : (((Finset.univ.powersetCard b).filter (fun B => i ∈ B)).filter (fun B => j ∈ B))
          = (Finset.univ.powersetCard b).filter (fun B => {i, j} ⊆ B) := by
        rw [Finset.filter_filter]
        apply Finset.filter_congr
        intro B _
        simp [Finset.insert_subset_iff]
      rw [this]
      have hcard2 : ({i, j} : Finset (Fin n)).card = 2 := by
        rw [Finset.card_pair (Ne.symm hji)]
      by_cases h2 : 2 ≤ b
      · rw [OMA.cnt_aux_1902 n b {i, j} (by omega), hcard2]
        simp [hMdef, h2]
      · have hM : M = 0 := by simp [hMdef, h2]
        rw [hM]
        simp only [Nat.cast_zero, Nat.cast_eq_zero, Finset.card_eq_zero]
        rw [Finset.filter_eq_empty_iff]
        intro B hB hsub
        rw [Finset.mem_powersetCard] at hB
        have := Finset.card_le_card hsub
        omega
  -- main per-point bound
  set S : ℝ := ∑ j, L j with hS
  set Lmax : ℝ := ⨆ j : Fin n, L j with hLmax
  have hLle : ∀ i, L i ≤ Lmax := fun i => le_ciSup (Set.finite_range L).bddAbove i
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hbnR : (b : ℝ) ≤ n := by exact_mod_cast hbn
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hpt : ∀ i : Fin n,
      ∑ B ∈ (Finset.univ.powersetCard b).filter (fun B => i ∈ B), LB B ≤
        (1 / (b : ℝ)) * ((M : ℝ) * S + ((N : ℝ) - M) * L i) := by
    intro i
    have h1 : ∑ B ∈ (Finset.univ.powersetCard b).filter (fun B => i ∈ B), LB B ≤
        ∑ B ∈ (Finset.univ.powersetCard b).filter (fun B => i ∈ B),
          (1 / (b : ℝ)) * ∑ j ∈ B, L j := by
      apply Finset.sum_le_sum
      intro B hB
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hB
      exact hLB B hB.1.2
    refine h1.trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm' (t' := Finset.univ)
      (s' := fun j => ((Finset.univ.powersetCard b).filter (fun B => i ∈ B)).filter (fun B => j ∈ B))]
    · simp only [Finset.sum_const, nsmul_eq_mul]
      simp only [hcount i]
      simp only [add_mul, Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hS]
    · intro B j
      simp
  have hMleN : (M : ℝ) ≤ N := by nlinarith
  have hsup : (⨆ i : Fin n, ∑ B ∈ (Finset.univ.powersetCard b).filter (fun B => i ∈ B), LB B) ≤
      (1 / (b : ℝ)) * ((M : ℝ) * S + ((N : ℝ) - M) * Lmax) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    apply ciSup_le
    intro i
    refine (hpt i).trans ?_
    have hb0 : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    have := hLle i
    have h3 : ((N : ℝ) - M) * L i ≤ ((N : ℝ) - M) * Lmax :=
      mul_le_mul_of_nonneg_left this (by linarith)
    nlinarith
  unfold OMA.S_arxiv_1902_00071.expectedSmoothness OMA.S_arxiv_1902_00071.simpleBound
  rw [← hNdef, ← hS, ← hLmax]
  have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left hsup hN0).trans (le_of_eq ?_)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hM' : (M : ℝ) = N * ((b : ℝ) - 1) / ((n : ℝ) - 1) := by
    rw [eq_div_iff hn1]; exact hMN
  rw [hM']
  have hb0 : (b : ℝ) ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hN0' : (N : ℝ) ≠ 0 := ne_of_gt hNR
  field_simp
  ring
