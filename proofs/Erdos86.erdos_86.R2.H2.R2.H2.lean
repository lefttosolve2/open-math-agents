import OMAReductions.R_Erdos86_erdos_86_R2_H2_R2

/-!
Proof of OMA.R_Erdos86_erdos_86_R2_H2_R2.H2 by direct hypercube coordinate edge counting:
deleting all edges parallel to a coordinate subset S removes at most S.card * 2 ^ (n - 1) edges,
forcing (ε / 2) * n ≤ S.card, which contradicts S.card ^ 2 ≤ 10000 * n for n > 40000 / ε ^ 2.
-/

open Filter SimpleGraph Finset
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R2_H2_R2.H2 := by
  intro ε hε _hε13
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (40000 / ε ^ 2)
  filter_upwards [eventually_ge_atTop (max 1 N₀)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N₀ ≤ n := le_trans (le_max_right _ _) hn
  intro H hH dbar V hEdge _hV _hfree hCut
  exfalso
  obtain ⟨S, hScard, hH'_bound⟩ := hCut
  let H' : SimpleGraph (Fin n → Bool) :=
    { Adj := fun u v => H.Adj u v ∧ ∃ i : Fin n, i ∉ S ∧ v = Function.update u i (!u i)
      symm := ⟨by
        rintro u v ⟨huv, i, hi, rfl⟩
        refine ⟨huv.symm, i, hi, ?_⟩
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]⟩
      loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩ }
  have hH'_le : H' ≤ hypercube n := fun _ _ h => hH h.1
  have hH'_ncard : (H'.edgeSet.ncard : ℝ) ≤ (1 / 2 + ε / 2) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) :=
    hH'_bound H' (fun _ _ h => h)
  have hsumH := OMA.R_Erdos86_erdos_86_R2.sum_adj_dir_eq_sum_degree H hH
  have hsumH' := OMA.R_Erdos86_erdos_86_R2.sum_adj_dir_eq_sum_degree H' hH'_le
  have hsplit : 2 * H.edgeSet.ncard ≤ S.card * 2 ^ n + 2 * H'.edgeSet.ncard := by
    rw [← hsumH, ← hsumH']
    have hpart : ∑ i : Fin n, ∑ v : Fin n → Bool,
          (if H.Adj v (Function.update v i (!v i)) then (1 : ℕ) else 0) =
        ∑ i ∈ S, ∑ v : Fin n → Bool,
          (if H.Adj v (Function.update v i (!v i)) then (1 : ℕ) else 0) +
        ∑ i ∈ Finset.univ \ S, ∑ v : Fin n → Bool,
          (if H.Adj v (Function.update v i (!v i)) then (1 : ℕ) else 0) := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
    rw [hpart]
    apply Nat.add_le_add
    · calc ∑ i ∈ S, ∑ v : Fin n → Bool,
              (if H.Adj v (Function.update v i (!v i)) then (1 : ℕ) else 0)
          ≤ ∑ _i ∈ S, ∑ _v : Fin n → Bool, (1 : ℕ) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ => ?_
            split_ifs <;> omega
        _ = S.card * 2 ^ n := by simp
    · calc ∑ i ∈ Finset.univ \ S, ∑ v : Fin n → Bool,
              (if H.Adj v (Function.update v i (!v i)) then (1 : ℕ) else 0)
          = ∑ i ∈ Finset.univ \ S, ∑ v : Fin n → Bool,
              (if H'.Adj v (Function.update v i (!v i)) then (1 : ℕ) else 0) := by
            refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun v _ => ?_
            have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
            have hiff : H.Adj v (Function.update v i (!v i)) ↔
                H'.Adj v (Function.update v i (!v i)) :=
              ⟨fun h => ⟨h, i, hiS, rfl⟩, fun h => h.1⟩
            simp [hiff]
        _ ≤ ∑ i : Fin n, ∑ v : Fin n → Bool,
              (if H'.Adj v (Function.update v i (!v i)) then (1 : ℕ) else 0) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            split_ifs <;> rfl
  have hsplitR : (2 : ℝ) * (H.edgeSet.ncard : ℝ) ≤
      (S.card : ℝ) * (2 : ℝ) ^ n + (2 : ℝ) * (H'.edgeSet.ncard : ℝ) := by
    exact_mod_cast hsplit
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1 : ℕ) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1 : ℕ) := by positivity
  rw [hpow] at hsplitR
  have hS_lb : (ε / 2) * (n : ℝ) ≤ (S.card : ℝ) := by
    nlinarith only [hEdge, hH'_ncard, hsplitR, hpow_pos]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsq : ((ε / 2) * (n : ℝ)) ^ 2 ≤ (S.card : ℝ) ^ 2 := by
    have hpos : (0 : ℝ) ≤ (ε / 2) * (n : ℝ) := by positivity
    nlinarith only [hS_lb, hpos]
  have hn_gt : 40000 / ε ^ 2 < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hnN)
  have h40 : 40000 < ε ^ 2 * (n : ℝ) := by
    have hε2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
    rw [div_lt_iff₀ hε2] at hn_gt
    linarith
  nlinarith only [hsq, hScard, h40, hn_pos]
