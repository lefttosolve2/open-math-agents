import OMAStatements.S_mo_464110
import Mathlib

open Matrix OMA.S_mo_464110
open scoped BigOperators

private theorem score_eq_trace {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) : trace (A * selector s * B * selector s) = score A B s := by
  classical
  simp only [trace, diag_apply, selector, mul_diagonal]
  simp_rw [Matrix.mul_apply (M := A * diagonal _) (N := B), mul_diagonal]
  have hs : (Finset.univ.filter fun i => i ∈ s) = s := by ext; simp
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, ← Finset.sum_filter, hs, score]

private theorem fold_max (xs : List ℝ) (a : ℝ) :
    IsGreatest {r : ℝ | r = a ∨ r ∈ xs} (xs.foldl max a) := by
  induction xs generalizing a with
  | nil =>
    exact ⟨Or.inl rfl, fun x hx => by simpa using (show x = a from hx.resolve_right List.not_mem_nil).le⟩
  | cons b xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨hm, hle⟩ := ih (max a b)
    refine ⟨?_, ?_⟩
    · rcases hm with hm | hm
      · by_cases hab : a ≤ b
        · exact Or.inr (List.mem_cons.mpr (Or.inl (hm.trans (max_eq_right hab))))
        · exact Or.inl (hm.trans (max_eq_left (le_of_not_ge hab)))
      · exact Or.inr (List.mem_cons_of_mem _ hm)
    · intro r hr
      rcases hr with hr | hr
      · exact hr.le.trans ((le_max_left _ _).trans (hle (Or.inl rfl)))
      · rcases List.mem_cons.mp hr with hr | hr
        · exact hr.le.trans ((le_max_right _ _).trans (hle (Or.inl rfl)))
        · exact hle (Or.inr hr)

theorem OMA.solution : type_of% @OMA.S_mo_464110.main := by
  classical
  intro n m _ A B _ _ initial hi
  have habs (x y : ℝ) : (x + y + |x - y|) / 2 = max x y := by
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]
      ring
  unfold value
  simp only [habs]
  convert fold_max
    (((Finset.univ.powersetCard m : Finset (Finset (Fin n))).toList).map (score A B))
    (score A B initial) using 1
  ext r
  simp only [Set.mem_ofPred_eq, score_eq_trace, List.mem_map, Finset.mem_toList,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact Or.inr ⟨s, hs, rfl⟩
  · rintro (h | ⟨s, hs, rfl⟩)
    · exact ⟨initial, hi, h⟩
    · exact ⟨s, hs, rfl⟩
