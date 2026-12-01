import OMAStatements.S_oeis_a283882

private theorem aux_nonneg (f : ℕ) (m : ℤ) : 0 ≤ OMA.S_oeis_a283882.aux f m := by
  induction f generalizing m with
  | zero => simp [OMA.S_oeis_a283882.aux]
  | succ f ih =>
    rw [OMA.S_oeis_a283882.aux]
    split
    · simp
    · exact add_nonneg (ih _) (ih _)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283882.main) := by
  intro h
  have q := (h.2.2.1 250).2.1 (by norm_num) (by norm_num)
  have qneg : OMA.S_oeis_a283882.a (5 * 250 + 1) = (-1173631277751953 : ℤ) := by
    convert q using 1 <;> norm_num
  have hn : 0 ≤ OMA.S_oeis_a283882.a (5 * 250 + 1) := aux_nonneg _ _
  omega
