import OMAStatements.S_mo_134715

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_134715

private lemma lloyd2_eq (n : ℕ) (x : ℤ) :
    2 * lloyd 2 n 2 x = (2 * x - (n : ℤ) - 1) ^ 2 - ((n : ℤ) - 1) := by
  unfold lloyd
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : ∀ y : ℤ, Ring.choose y 0 = 1 := fun _ => Ring.choose_zero_right _
  have hc1 : ∀ y : ℤ, Ring.choose y 1 = y := fun _ => Ring.choose_one_right _
  have hc2 : ∀ y : ℤ, 2 * Ring.choose y 2 = y * (y - 1) := fun y => by
    simpa [Ring.choose_one_right, nsmul_eq_mul] using
      Ring.choose_smul_choose y (n := 2) (k := 1) (by decide)
  have h1 := hc2 ((n : ℤ) - x)
  have h2 := hc2 (x - 1)
  rw [hc0, hc0, hc1, hc1]
  norm_num
  linear_combination h1 + h2

private lemma main_aux : ∀ n : ℕ, (∃ x : ℤ, lloyd 2 n 2 x = 0) ↔ ∃ l : ℕ, n = l ^ 2 + 1 := by
  intro n
  constructor
  · rintro ⟨x, hx⟩
    have h := lloyd2_eq n x
    rw [hx, mul_zero] at h
    have hsq : (2 * x - (n : ℤ) - 1) ^ 2 = (n : ℤ) - 1 := by linarith
    refine ⟨(2 * x - (n : ℤ) - 1).natAbs, ?_⟩
    zify
    rw [sq_abs]
    linarith
  · rintro ⟨l, rfl⟩
    have heven : 2 ∣ ((l : ℤ) ^ 2 + (l : ℤ) + 2) := by
      have : ((l : ℤ) ^ 2 + (l : ℤ)) = (l : ℤ) * ((l : ℤ) + 1) := by ring
      rcases Int.even_or_odd (l : ℤ) with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨2 * k ^ 2 + k + 1, ?_⟩; rw [hk]; ring
      · refine ⟨2 * k ^ 2 + 3 * k + 2, ?_⟩; rw [hk]; ring
    obtain ⟨x, hx⟩ := heven
    refine ⟨x, ?_⟩
    have h := lloyd2_eq (l ^ 2 + 1) x
    have h2 : 2 * x - ((l ^ 2 + 1 : ℕ) : ℤ) - 1 = (l : ℤ) := by
      push_cast; linarith
    rw [h2] at h
    push_cast at h
    linarith

end OMA.S_mo_134715

theorem OMA.solution : type_of% @OMA.S_mo_134715.main := OMA.S_mo_134715.main_aux
