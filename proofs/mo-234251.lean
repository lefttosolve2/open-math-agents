import OMAStatements.S_mo_234251
import Mathlib

open OMA.S_mo_234251 in
theorem OMA.solution : type_of% @OMA.S_mo_234251.main := by
  intro V
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * V < k := exists_nat_gt (2 * V)
  set a : Fin k → ℝ := fun j => ((j : ℝ) + 1) / (4 * ((k : ℝ) + 1)) with ha
  have hk0 : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by positivity
  have ha0 : ∀ j, 0 < a j := fun j => by simp only [ha]; positivity
  have ha1 : ∀ j, a j ≤ 1 / 4 := by
    intro j
    simp only [ha]
    rw [div_le_iff₀ hk0]
    have : (j : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
    linarith
  have hainj : ∀ i j, a i = a j → i = j := by
    intro i j h
    simp only [ha] at h
    rw [div_left_inj' hk0.ne'] at h
    exact Fin.ext (by exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = (j : ℕ)))
  let B : Fin k → Set ℝ := fun j => {a j, 1 - a j}
  let A0 : Set ℝ := Set.Icc 0 1 \ Set.iUnion B
  let A : Fin (k + 1) → Set ℝ := Fin.cases A0 B
  have hB : ∀ j, B j ⊆ Set.Icc 0 1 := by
    intro j x hx
    rcases hx with rfl | rfl
    · exact ⟨(ha0 j).le, by linarith [ha1 j]⟩
    · exact ⟨by linarith [ha1 j], by linarith [ha0 j]⟩
  have h0 : (0 : ℝ) ∈ A0 := by
    refine ⟨⟨le_refl _, zero_le_one⟩, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro j hx
    simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h
    · linarith [ha0 j]
    · linarith [ha1 j]
  have h1 : (1 : ℝ) ∈ A0 := by
    refine ⟨⟨zero_le_one, le_refl _⟩, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro j hx
    simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h
    · linarith [ha1 j]
    · linarith [ha0 j]
  refine ⟨k + 1, A, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact ⟨0, h0⟩
    | succ j => exact ⟨a j, Or.inl rfl⟩
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        exact Set.disjoint_left.2 (fun x hx hxB => hx.2 (Set.mem_iUnion.2 ⟨j, hxB⟩))
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        exact Set.disjoint_left.2 (fun x hxB hx => hx.2 (Set.mem_iUnion.2 ⟨i, hxB⟩))
      | succ j =>
        have hij' : i ≠ j := fun h => hij (by rw [h])
        refine Set.disjoint_left.2 (fun x hx hx' => ?_)
        simp only [A, Fin.cases_succ, B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx'
        rcases hx with rfl | rfl <;> rcases hx' with h | h
        · exact hij' (hainj _ _ h)
        · linarith [ha1 i, ha1 j, ha0 i, ha0 j]
        · linarith [ha1 i, ha1 j, ha0 i, ha0 j]
        · exact hij' (hainj _ _ (by linarith))
  · ext x
    simp only [Set.mem_iUnion, Fin.exists_fin_succ, A, Fin.cases_zero, Fin.cases_succ]
    constructor
    · rintro (hx | ⟨j, hx⟩)
      · exact hx.1
      · exact hB j hx
    · intro hx
      by_cases hU : x ∈ Set.iUnion B
      · exact Or.inr (Set.mem_iUnion.1 hU)
      · exact Or.inl ⟨hx, hU⟩
  · rw [Fin.sum_univ_succ]
    simp only [A, Fin.cases_zero, Fin.cases_succ, B]
    have hs : sSup A0 = 1 := IsGreatest.csSup_eq ⟨h1, fun x hx => hx.1.2⟩
    have hi : sInf A0 = 0 := IsLeast.csInf_eq ⟨h0, fun x hx => hx.1.1⟩
    rw [hs, hi]
    have hterm : ∀ j, (1 : ℝ) / 2 ≤ sSup {a j, 1 - a j} - sInf {a j, 1 - a j} := by
      intro j
      rw [csSup_pair, csInf_pair, max_eq_right (by linarith [ha1 j]), min_eq_left (by linarith [ha1 j])]
      linarith [ha1 j]
    have hsum : ∑ j : Fin k, (1 : ℝ) / 2 ≤ ∑ j : Fin k, (sSup {a j, 1 - a j} - sInf {a j, 1 - a j}) :=
      Finset.sum_le_sum (fun j _ => hterm j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
