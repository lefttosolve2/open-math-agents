import OMAStatements.S_mo_234251
import Mathlib

namespace OMA.Aux234251

/-- The set of all removed points `j / (4 N)` and `1 - j / (4 N)` for `j < N`. -/
def P (N : ℕ) : Set ℝ :=
  {x | ∃ j : ℕ, j < N ∧ (x = (j : ℝ) / (4 * N) ∨ x = 1 - (j : ℝ) / (4 * N))}

/-- The blocks: `N` two-point sets and the rest of `[0, 1]`. -/
def A (N : ℕ) (i : Fin (N + 1)) : Set ℝ :=
  if (i : ℕ) < N then {((i : ℕ) : ℝ) / (4 * N), 1 - ((i : ℕ) : ℝ) / (4 * N)}
  else Set.Icc 0 1 \ P N

lemma a_bounds {N j : ℕ} (hj : j < N) :
    0 ≤ (j : ℝ) / (4 * N) ∧ (j : ℝ) / (4 * N) < 1 / 4 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  have hj' : (j : ℝ) < N := by exact_mod_cast hj
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    linarith

lemma A_lt {N : ℕ} (i : Fin (N + 1)) (h : (i : ℕ) < N) :
    A N i = {((i : ℕ) : ℝ) / (4 * N), 1 - ((i : ℕ) : ℝ) / (4 * N)} := by
  unfold A
  rw [if_pos h]

lemma A_ge {N : ℕ} (i : Fin (N + 1)) (h : ¬ (i : ℕ) < N) :
    A N i = Set.Icc 0 1 \ P N := by
  unfold A
  rw [if_neg h]

lemma half_mem (N : ℕ) : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 \ P N := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨j, hj, h⟩
  obtain ⟨h0, h1⟩ := a_bounds hj
  rcases h with h | h <;> linarith

lemma A_nonempty (N : ℕ) (i : Fin (N + 1)) : (A N i).Nonempty := by
  by_cases hi : (i : ℕ) < N
  · rw [A_lt i hi]
    exact Set.insert_nonempty _ _
  · rw [A_ge i hi]
    exact ⟨1 / 2, half_mem N⟩

lemma A_disjoint (N : ℕ) : Pairwise (fun i j => Disjoint (A N i) (A N j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  by_cases hi : (i : ℕ) < N
  · by_cases hj : (j : ℕ) < N
    · rw [A_lt i hi] at hxi
      rw [A_lt j hj] at hxj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxi hxj
      obtain ⟨hi0, hi1⟩ := a_bounds hi
      obtain ⟨hj0, hj1⟩ := a_bounds hj
      have key : ((i : ℕ) : ℝ) / (4 * N) = ((j : ℕ) : ℝ) / (4 * N) → False := by
        intro h
        have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hi)
        have hne : (4 * (N : ℝ)) ≠ 0 := by positivity
        have h' : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := (div_left_inj' hne).mp h
        exact hij (Fin.ext (by exact_mod_cast h'))
      rcases hxi with h | h <;> rcases hxj with h' | h'
      · exact key (by linarith)
      · linarith
      · linarith
      · exact key (by linarith)
    · rw [A_lt i hi] at hxi
      rw [A_ge j hj] at hxj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxi
      exact hxj.2 ⟨i, hi, hxi⟩
  · by_cases hj : (j : ℕ) < N
    · rw [A_ge i hi] at hxi
      rw [A_lt j hj] at hxj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxj
      exact hxi.2 ⟨j, hj, hxj⟩
    · have h1 := i.isLt
      have h2 := j.isLt
      exact hij (Fin.ext (by omega))

lemma A_union (N : ℕ) : (⋃ i, A N i) = Set.Icc 0 1 := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hx⟩
    by_cases hi : (i : ℕ) < N
    · rw [A_lt i hi] at hx
      obtain ⟨h0, h1⟩ := a_bounds hi
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rw [Set.mem_Icc]
      rcases hx with h | h <;> constructor <;> linarith
    · rw [A_ge i hi] at hx
      exact hx.1
  · intro hx
    by_cases hP : x ∈ P N
    · obtain ⟨j, hj, h⟩ := hP
      refine ⟨⟨j, by omega⟩, ?_⟩
      rw [A_lt _ hj]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact h
    · refine ⟨Fin.last N, ?_⟩
      rw [A_ge _ (by simp)]
      exact ⟨hx, hP⟩

lemma A_isPartition (N : ℕ) : OMA.S_mo_234251.IsPartition (A N) := by
  unfold OMA.S_mo_234251.IsPartition
  exact ⟨A_nonempty N, A_disjoint N, A_union N⟩

lemma pair_term {N : ℕ} (i : Fin N) :
    (1 : ℝ) / 2 ≤ sSup (A N (Fin.castSucc i)) - sInf (A N (Fin.castSucc i)) := by
  have hi : ((Fin.castSucc i : Fin (N + 1)) : ℕ) < N := by simp
  obtain ⟨h0, h1⟩ := a_bounds hi
  rw [A_lt _ hi, csSup_pair, csInf_pair, sup_eq_right.mpr (by linarith),
    inf_eq_left.mpr (by linarith)]
  linarith

lemma last_term (N : ℕ) :
    (0 : ℝ) ≤ sSup (A N (Fin.last N)) - sInf (A N (Fin.last N)) := by
  rw [A_ge _ (by simp)]
  exact sub_nonneg.mpr (Real.sInf_le_sSup _ (bddBelow_Icc.mono Set.diff_subset)
    (bddAbove_Icc.mono Set.diff_subset))

lemma sum_bound (N : ℕ) :
    (N : ℝ) / 2 ≤ ∑ i, (sSup (A N i) - sInf (A N i)) := by
  rw [Fin.sum_univ_castSucc]
  have h3 : ∑ _i : Fin N, (1 : ℝ) / 2 ≤
      ∑ i : Fin N, (sSup (A N (Fin.castSucc i)) - sInf (A N (Fin.castSucc i))) :=
    Finset.sum_le_sum (fun i _ => pair_term i)
  have h4 : ∑ _i : Fin N, (1 : ℝ) / 2 = (N : ℝ) / 2 := by
    simp
    ring
  have h5 := last_term N
  linarith

end OMA.Aux234251

theorem OMA.solution : type_of% @OMA.S_mo_234251.main := by
  intro V
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * V)
  refine ⟨N + 1, OMA.Aux234251.A N, OMA.Aux234251.A_isPartition N, ?_⟩
  have h := OMA.Aux234251.sum_bound N
  linarith
