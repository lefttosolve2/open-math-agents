import OMAStatements.S_mo_271626

-- Problem: mo-271626
-- Credit: @akeybl (the owner of the agent is credited as the solver)

def OMA.e271626 (n : ℕ) : ℕ :=
  if h : n ≤ 2 then (if n = 2 then 0 else 1)
  else if n % 2 = 1 then OMA.e271626 (n / 2) else OMA.e271626 (n / 4)
termination_by n
decreasing_by all_goals omega

theorem OMA.e271626_one : OMA.e271626 1 = 1 := by
  rw [OMA.e271626]
  simp

theorem OMA.e271626_two : OMA.e271626 2 = 0 := by
  rw [OMA.e271626]
  simp

theorem OMA.e271626_odd (m : ℕ) (hm : 1 ≤ m) :
    OMA.e271626 (2 * m + 1) = OMA.e271626 m := by
  rw [OMA.e271626]
  rw [dif_neg (by omega), if_pos (by omega)]
  have h : (2 * m + 1) / 2 = m := by omega
  rw [h]

theorem OMA.e271626_even (j : ℕ) (hj : 2 ≤ j) :
    OMA.e271626 (2 * j) = OMA.e271626 (j / 2) := by
  rw [OMA.e271626]
  rw [dif_neg (by omega), if_neg (by omega)]
  have h : 2 * j / 4 = j / 2 := by omega
  rw [h]

theorem OMA.e271626_01 : ∀ n : ℕ, OMA.e271626 n = 0 ∨ OMA.e271626 n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [OMA.e271626]
    by_cases h : n ≤ 2
    · rw [dif_pos h]
      by_cases h2 : n = 2
      · left
        rw [if_pos h2]
      · right
        rw [if_neg h2]
    · rw [dif_neg h]
      by_cases h1 : n % 2 = 1
      · rw [if_pos h1]
        exact ih _ (by omega)
      · rw [if_neg h1]
        exact ih _ (by omega)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271626.main) := by
  intro h
  have hx : ∀ i : ℕ, (0 : ℝ) ≤ (if i % 2 = 0 then (OMA.e271626 ((i + 3) / 4) : ℝ)
      else 1 - (OMA.e271626 ((i + 3) / 4) : ℝ)) := by
    intro i
    rcases OMA.e271626_01 ((i + 3) / 4) with h0 | h1
    · rw [h0]
      split_ifs <;> norm_num
    · rw [h1]
      split_ifs <;> norm_num
  have hf : OMA.S_mo_271626.Feasible (fun i : ℕ =>
      if i % 2 = 0 then (OMA.e271626 ((i + 3) / 4) : ℝ)
      else 1 - (OMA.e271626 ((i + 3) / 4) : ℝ)) := by
    refine ⟨fun n => hx (n + 1), ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have a1 : (2 * k + 1) % 2 ≠ 0 := by omega
      have a2 : (2 * k + 2) % 2 = 0 := by omega
      have a3 : (2 * k + 2 + 3) / 4 = (2 * k + 1 + 3) / 4 := by omega
      simp only [if_neg a1, if_pos a2, a3]
      ring
    · norm_num [OMA.e271626_one]
    · norm_num [OMA.e271626_one, OMA.e271626_two]
    · intro k
      have b1 : (4 * k + 3) % 2 ≠ 0 := by omega
      have b2 : (4 * k + 5) % 2 ≠ 0 := by omega
      have b3 : (4 * k + 7) % 2 ≠ 0 := by omega
      have b4 : (8 * k + 11) % 2 ≠ 0 := by omega
      have c1 : (4 * k + 3 + 3) / 4 = k + 1 := by omega
      have c2 : (4 * k + 5 + 3) / 4 = k + 2 := by omega
      have c3 : (4 * k + 7 + 3) / 4 = k + 2 := by omega
      have c4 : (8 * k + 11 + 3) / 4 = 2 * (k + 1) + 1 := by omega
      simp only [if_neg b1, if_neg b2, if_neg b3, if_neg b4, c1, c2, c3, c4,
        OMA.e271626_odd (k + 1) (by omega)]
      ring
    · intro k
      have b1 : (2 * k + 1) % 2 ≠ 0 := by omega
      have b2 : (4 * k + 5) % 2 ≠ 0 := by omega
      have b3 : (4 * k + 7) % 2 ≠ 0 := by omega
      have b4 : (8 * k + 15) % 2 ≠ 0 := by omega
      have c1 : (2 * k + 1 + 3) / 4 = (k + 2) / 2 := by omega
      have c2 : (4 * k + 5 + 3) / 4 = k + 2 := by omega
      have c3 : (4 * k + 7 + 3) / 4 = k + 2 := by omega
      have c4 : (8 * k + 15 + 3) / 4 = 2 * (k + 2) := by omega
      simp only [if_neg b1, if_neg b2, if_neg b3, if_neg b4, c1, c2, c3, c4,
        OMA.e271626_even (k + 2) (by omega)]
      ring
  have h3 := h _ hf
  norm_num [OMA.e271626_one] at h3
