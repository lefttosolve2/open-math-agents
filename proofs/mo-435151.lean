import OMAStatements.S_mo_435151

namespace OMA.P_mo_435151
open OMA.S_mo_435151 
open scoped BigOperators

theorem solution :
    ∀ (k n : ℕ) (x : Fin n → Fin (k + 1) → ℝ)
      (S : Finset (Fin n)),
      (∃ u : Fin (k + 1) → ℝ, (∑ j, u j ^ 2) = 1 ∧
        ∀ i ∈ S, 0 ≤ ∑ j, u j * x i j) ↔
      ∃ (j : Fin (k + 1)) (v : Fin (k + 1) → ℝ),
        (v j = 1 ∨ v j = -1) ∧ ∀ i ∈ S, 0 ≤ ∑ l, v l * x i l := by
  intro k n x S
  constructor
  · rintro ⟨u, hu1, huS⟩
    have hne : ∃ j : Fin (k + 1), u j ≠ 0 := by
      by_contra hall
      have hz : ∀ j : Fin (k + 1), u j = 0 := fun j => not_not.mp (fun h => hall ⟨j, h⟩)
      have h0 : (∑ j : Fin (k + 1), u j ^ 2) = 0 := by simp [hz]
      linarith
    obtain ⟨j, hj⟩ := hne
    have habs : 0 < |u j| := abs_pos.mpr hj
    refine ⟨j, fun l => u l / |u j|, ?_, fun i hi => ?_⟩
    · dsimp only
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · right; rw [abs_of_neg hlt, div_neg, div_self hj]
      · left; rw [abs_of_pos hgt, div_self hj]
    · have hsum : (∑ l, (u l / |u j|) * x i l) = (∑ l, u l * x i l) / |u j| := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro l _; ring
      rw [hsum]
      exact div_nonneg (huS i hi) (le_of_lt habs)
  · rintro ⟨j, v, hvj, hvS⟩
    have hsq_pos : 0 < ∑ l : Fin (k + 1), v l ^ 2 := by
      have hle : v j ^ 2 ≤ ∑ l : Fin (k + 1), v l ^ 2 :=
        Finset.single_le_sum (fun l _ => sq_nonneg (v l)) (Finset.mem_univ j)
      have hvj1 : v j ^ 2 = 1 := by rcases hvj with h | h <;> rw [h] <;> norm_num
      linarith
    set r : ℝ := Real.sqrt (∑ l : Fin (k + 1), v l ^ 2)
    have hrpos : 0 < r := Real.sqrt_pos.mpr hsq_pos
    refine ⟨fun l => v l / r, ?_, fun i hi => ?_⟩
    · simp_rw [div_pow, ← Finset.sum_div]
      rw [Real.sq_sqrt (le_of_lt hsq_pos), div_self (ne_of_gt hsq_pos)]
    · have hsum : (∑ l, (v l / r) * x i l) = (∑ l, v l * x i l) / r := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro l _; ring
      rw [hsum]
      exact div_nonneg (hvS i hi) (le_of_lt hrpos)

end OMA.P_mo_435151

theorem OMA.solution : type_of% @OMA.S_mo_435151.main := OMA.P_mo_435151.solution
