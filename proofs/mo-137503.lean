import OMAStatements.S_mo_137503
open OMA.S_mo_137503
noncomputable def Xw (n : ℕ) : ℝ :=
  if n = 0 then 7 else if n = 1 then 1 else if n = 2 then 3
  else if n = 3 then 3 + Real.sqrt 70 else 1
lemma Xw_pos (n : ℕ) : 0 < Xw n := by
  unfold Xw
  split_ifs <;> positivity
lemma hX0 : Xw 0 = 7 := by simp [Xw]
lemma hX1 : Xw 1 = 1 := by simp [Xw]
lemma hX2 : Xw 2 = 3 := by simp [Xw]
lemma hr2 : (Xw 3 - 3) ^ 2 = 70 := by
  have h3 : Xw 3 = 3 + Real.sqrt 70 := by simp [Xw]
  rw [h3, add_sub_cancel_left]
  exact Real.sq_sqrt (by norm_num)
lemma sol (ρ D : ℝ)
    (h1 : 1 / (ρ + D * 7 ^ 2) + 1 / (ρ + D * 1 ^ 2) + 1 / (ρ + D * 3 ^ 2) =
      (1 - 7) ^ 2 / (ρ + D * 7 ^ 2) ^ 2 + (3 - 1) ^ 2 / (ρ + D * 1 ^ 2) ^ 2 +
        70 / (ρ + D * 3 ^ 2) ^ 2)
    (h2 : 7 ^ 2 / (ρ + D * 7 ^ 2) + 1 ^ 2 / (ρ + D * 1 ^ 2) + 3 ^ 2 / (ρ + D * 3 ^ 2) =
      7 ^ 2 * (1 - 7) ^ 2 / (ρ + D * 7 ^ 2) ^ 2 + 1 ^ 2 * (3 - 1) ^ 2 / (ρ + D * 1 ^ 2) ^ 2 +
        3 ^ 2 * 70 / (ρ + D * 3 ^ 2) ^ 2) :
    Eq1 2 Xw ρ D ∧ Eq2 2 Xw ρ D := by
  constructor
  · unfold Eq1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
      hX0, hX1, hX2, hr2]
    exact h1
  · unfold Eq2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
      hX0, hX1, hX2, hr2]
    exact h2
lemma sol1 : Eq1 2 Xw (11 / 30) (121 / 30) ∧ Eq2 2 Xw (11 / 30) (121 / 30) :=
  sol _ _ (by norm_num) (by norm_num)
lemma sol2 : Eq1 2 Xw (961 / 40) (31 / 40) ∧ Eq2 2 Xw (961 / 40) (31 / 40) :=
  sol _ _ (by norm_num) (by norm_num)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137503.main) := by
  intro h
  have hS := h 2 (by norm_num) Xw Xw_pos
  have hx : ((11 / 30 : ℝ), (121 / 30 : ℝ)) ∈
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ Eq1 2 Xw p.1 p.2 ∧ Eq2 2 Xw p.1 p.2} :=
    ⟨by norm_num, by norm_num, sol1.1, sol1.2⟩
  have hy : ((961 / 40 : ℝ), (31 / 40 : ℝ)) ∈
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ Eq1 2 Xw p.1 p.2 ∧ Eq2 2 Xw p.1 p.2} :=
    ⟨by norm_num, by norm_num, sol2.1, sol2.2⟩
  have e := hS hx hy
  rw [Prod.mk.injEq] at e
  norm_num at e
