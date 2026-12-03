import OMAStatements.S_mo_372054

namespace OMA.P_mo_372054

open OMA.S_mo_372054

private theorem alternating_lengths {n : ℕ} (D : DyckRegion n) (a b : ℕ)
    (hb : b ≤ n + 1) (hab : a ≤ b) (ha : D.l (b - 1) ≤ a) :
    alternating (injectiveLengths D.l a b) = (b : ℤ) - a := by
  by_cases h : a < b
  · have hmono : D.l (a - 1) ≤ D.l (b - 1) :=
      D.left_mono _ _ (by omega) (by omega)
    have hind := alternating_lengths D (D.l (b - 1)) a (by omega) ha hmono
    rw [injectiveLengths, dif_pos h, alternating, hind]
    omega
  · rw [injectiveLengths, dif_neg h, alternating]
    omega
termination_by b

private theorem lengths_empty (l : ℕ → ℕ) (a b : ℕ) :
    injectiveLengths l a b = [] ↔ b ≤ a := by
  by_cases h : a < b
  · rw [injectiveLengths, dif_pos h]
    simp [Nat.not_le_of_gt h]
  · rw [injectiveLengths, dif_neg h]
    simp [Nat.le_of_not_gt h]

private theorem simple_injective_dimension {n : ℕ} (D : DyckRegion n)
    (i : ℕ) (hi : i ≤ n) :
    (injectiveLengths D.l i (i + 1)).length = 2 ↔
      0 < i ∧ D.l i < i ∧ D.l (i - 1) = D.l i := by
  have hb := D.left_bounds i hi
  have hm : D.l (i - 1) ≤ D.l i := D.left_mono _ _ (by omega) (by omega)
  rw [injectiveLengths, dif_pos (by omega : i < i + 1)]
  rw [Nat.add_sub_cancel, List.length_cons]
  by_cases h : D.l i < i
  · rw [injectiveLengths, dif_pos h, List.length_cons]
    have hr : 0 < i := by omega
    have he := lengths_empty D.l (D.l (i - 1)) (D.l i)
    constructor
    · intro hl
      have hlen : (injectiveLengths D.l (D.l (i - 1)) (D.l i)).length = 0 := by
        omega
      have hz := he.mp (List.length_eq_zero_iff.mp hlen)
      exact ⟨hr, h, by omega⟩
    · rintro ⟨_, _, hEq⟩
      rw [he.mpr (by omega)]
      rfl
  · rw [injectiveLengths, dif_neg h]
    simp [h]

private theorem right_criterion {n : ℕ} (D : DyckRegion n) :
    RightUC D ↔ endpointCriterion D := by
  unfold RightUC endpointCriterion
  constructor
  · rintro ⟨i, hi, hs, d, ds, hp, hu⟩
    have hsimple := (simple_injective_dimension D i hi).1 hs
    have hr := D.right_bounds i hi
    have hl := (D.incidence i (D.r i) hi hr.2).2 (le_refl _)
    have ht := alternating_lengths D i (D.r i + 1) (by omega) (by omega)
      (by rwa [Nat.add_sub_cancel])
    rw [hp, alternating] at ht
    rw [injectiveLengths, dif_pos (by omega : i < D.r i + 1), Nat.add_sub_cancel] at hp
    have hd : d = D.r i + 1 - D.l (D.r i) := (List.cons.inj hp).1.symm
    exact ⟨i, hi, hsimple.1, hsimple.2.1, hsimple.2.2, by omega⟩
  · rintro ⟨i, hi, hi0, hlt, heq, hu⟩
    have hr := D.right_bounds i hi
    have hl := (D.incidence i (D.r i) hi hr.2).2 (le_refl _)
    have ht := alternating_lengths D i (D.r i + 1) (by omega) (by omega)
      (by rwa [Nat.add_sub_cancel])
    have hp : injectiveLengths D.l i (D.r i + 1) =
        (D.r i + 1 - D.l (D.r i)) :: injectiveLengths D.l (D.l (D.r i)) i := by
      rw [injectiveLengths, dif_pos (by omega : i < D.r i + 1), Nat.add_sub_cancel]
    rw [hp, alternating] at ht
    exact ⟨i, hi, (simple_injective_dimension D i hi).2 ⟨hi0, hlt, heq⟩,
      _, _, hp, by omega⟩

end OMA.P_mo_372054

theorem OMA.solution : type_of% @OMA.S_mo_372054.main := by
  intro n D
  exact and_congr (OMA.P_mo_372054.right_criterion D)
    (OMA.P_mo_372054.right_criterion D.dual)
