import OMAStatements.S_mo_151489

theorem OMA.solution : type_of% @OMA.S_mo_151489.main := by
  intro x hx hx1
  have hg : Summable (fun n : ℕ => x^n) := summable_geometric_of_lt_one hx hx1
  have hn : ∀ n : ℕ, 0 ≤ (if Nat.Prime n then x^n else 0) := by
    intro n
    split_ifs <;> positivity
  have hb : ∀ n : ℕ, (if Nat.Prime n then x^n else 0) ≤ x^n := by
    intro n
    split_ifs <;> simp_all [pow_nonneg]
  have hs := Summable.of_nonneg_of_le hn hb hg
  refine ⟨hs, ?_⟩
  calc
    (∑' n : ℕ, if Nat.Prime n then x^n else 0) ≤ ∑' n : ℕ, x^n :=
      Summable.tsum_le_tsum hb hs hg
    _ = (1-x)⁻¹ := tsum_geometric_of_lt_one hx hx1