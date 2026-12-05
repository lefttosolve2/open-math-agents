import OMAStatements.S_mo_429258

namespace OMA.P_mo_429258
open OMA.S_mo_429258

theorem solution : ¬ (∀ x : ℝ,
    (∀ n : ℕ, ∃ a b : ℤ, 0 < (a : ℝ) * x * Real.pi + b ∧
      (a : ℝ) * x * Real.pi + b < 1 / (n.factorial : ℝ)) → Irrational x) := by
  intro H
  have h1 : Irrational (1 : ℝ) := H 1 (by
    intro n
    set N : ℕ := n.factorial + 1
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hinv : 1 / (N : ℝ) < 1 / (n.factorial : ℝ) := by
      apply one_div_lt_one_div_of_lt hfac_pos
      exact_mod_cast Nat.lt_succ_self n.factorial
    let bucket : Fin (N + 1) → Fin N := fun k =>
      ⟨⌊(N : ℝ) * Int.fract ((k.val : ℝ) * Real.pi)⌋₊, by
        have hf0 : 0 ≤ Int.fract ((k.val : ℝ) * Real.pi) := Int.fract_nonneg _
        have hf1 : Int.fract ((k.val : ℝ) * Real.pi) < 1 := Int.fract_lt_one _
        exact (Nat.floor_lt (mul_nonneg (le_of_lt hNpos) hf0)).mpr (by nlinarith)⟩
    have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
    obtain ⟨i, j, hij, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
    have hval : ⌊(N : ℝ) * Int.fract ((i.val : ℝ) * Real.pi)⌋₊ =
                ⌊(N : ℝ) * Int.fract ((j.val : ℝ) * Real.pi)⌋₊ :=
      congrArg Fin.val hbeq
    set fi : ℝ := Int.fract ((i.val : ℝ) * Real.pi)
    set fj : ℝ := Int.fract ((j.val : ℝ) * Real.pi)
    have hdiff_lt : |fi - fj| < 1 / (N : ℝ) := by
      have hi1 : (⌊(N : ℝ) * fi⌋₊ : ℝ) ≤ (N : ℝ) * fi :=
        Nat.floor_le (mul_nonneg (le_of_lt hNpos) (Int.fract_nonneg _))
      have hi2 : (N : ℝ) * fi < (⌊(N : ℝ) * fi⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj1 : (⌊(N : ℝ) * fj⌋₊ : ℝ) ≤ (N : ℝ) * fj :=
        Nat.floor_le (mul_nonneg (le_of_lt hNpos) (Int.fract_nonneg _))
      have hj2 : (N : ℝ) * fj < (⌊(N : ℝ) * fj⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [hval] at hi1 hi2
      rw [abs_lt]
      constructor
      · rw [← neg_div, div_lt_iff₀' hNpos]; linarith
      · rw [lt_div_iff₀' hNpos]; linarith
    have hne : fi ≠ fj := by
      intro heq
      have hsub : ((i.val : ℤ) - (j.val : ℤ) : ℝ) * Real.pi =
          ((⌊(i.val : ℝ) * Real.pi⌋ - ⌊(j.val : ℝ) * Real.pi⌋ : ℤ) : ℝ) := by
        have hi : fi = (i.val : ℝ) * Real.pi - ⌊(i.val : ℝ) * Real.pi⌋ := rfl
        have hj : fj = (j.val : ℝ) * Real.pi - ⌊(j.val : ℝ) * Real.pi⌋ := rfl
        push_cast; linarith
      have hqne : ((i.val : ℤ) - (j.val : ℤ) : ℝ) ≠ 0 := by
        intro hz
        have : (i.val : ℤ) = (j.val : ℤ) := sub_eq_zero.mp (by exact_mod_cast hz)
        exact hij (Fin.ext (by omega))
      apply irrational_pi
      refine ⟨((⌊(i.val : ℝ) * Real.pi⌋ - ⌊(j.val : ℝ) * Real.pi⌋ : ℤ) : ℚ) /
              ((i.val : ℤ) - (j.val : ℤ) : ℚ), ?_⟩
      push_cast at hsub hqne ⊢
      rw [div_eq_iff hqne]
      linarith
    have hfi : fi = (i.val : ℝ) * Real.pi - (⌊(i.val : ℝ) * Real.pi⌋ : ℝ) := rfl
    have hfj : fj = (j.val : ℝ) * Real.pi - (⌊(j.val : ℝ) * Real.pi⌋ : ℝ) := rfl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(j.val : ℤ) - (i.val : ℤ),
              ⌊(i.val : ℝ) * Real.pi⌋ - ⌊(j.val : ℝ) * Real.pi⌋, ?_, ?_⟩
      · push_cast; linarith
      · push_cast
        have : fj - fi = |fi - fj| := by rw [abs_of_neg (by linarith)]; ring
        linarith
    · refine ⟨(i.val : ℤ) - (j.val : ℤ),
              ⌊(j.val : ℝ) * Real.pi⌋ - ⌊(i.val : ℝ) * Real.pi⌋, ?_, ?_⟩
      · push_cast; linarith
      · push_cast
        have : fi - fj = |fi - fj| := by rw [abs_of_pos (by linarith)]
        linarith)
  exact h1 ⟨1, by norm_num⟩

end OMA.P_mo_429258

theorem OMA.solution : type_of% @OMA.S_mo_429258.main := OMA.P_mo_429258.solution
