import OMAStatements.S_mo_418037

open OMA.S_mo_418037

private theorem recurrence_closed (s q : ℝ) (h : 1 - s / 2 ≠ 0) (k : ℕ) :
    moserExponent s q k =
      (s / 2) ^ k * s + (2 - q) * (s / 2) * ((1 - (s / 2) ^ k) / (1 - s / 2)) := by
  have h₂ : 2 - s ≠ 0 := by
    intro hz
    apply h
    linarith
  induction k with
  | zero => simp [moserExponent]
  | succ k ih =>
    rw [moserExponent, ih, pow_succ]
    field_simp [h₂]
    <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_418037.main := by
  intro N hN s γ p q hγ hs hγp hp hγq hq k hk
  have ha : 0 < s / 2 := by linarith
  have hd : 1 - s / 2 ≠ 0 := by linarith
  have hq₂ : 0 < q - 2 := by linarith
  have hdiff :
      printedExponent s q k - moserExponent s q k = (q - 2) * (s / 2) ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [printedExponent, recurrence_closed s q hd]
    simp only [Nat.add_one_sub_one, pow_succ]
    have h₂ : 2 - s ≠ 0 := by linarith
    field_simp [h₂]
    <;> ring
  refine ⟨hdiff, sub_pos.mp ?_⟩
  rw [hdiff]
  exact mul_pos hq₂ (pow_pos ha k)
