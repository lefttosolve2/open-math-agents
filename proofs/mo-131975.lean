import OMAStatements.S_mo_131975

/-! A single irrational spike is invisible on every rational grid. The degree-zero
case would force the spike to agree with its value at zero. This is the same
counterexample principle used by the previous proof. -/

open OMA.S_mo_131975

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131975.main) := by
  classical
  intro h
  obtain ⟨r, hr, h0, h1⟩ := exists_irrational_btwn (zero_lt_one : (0 : ℝ) < 1)
  let f (x : ℝ) : ℝ := if x = r then 1 else 0
  have vanish (m : ℕ) : ∀ n i, dividedDifference (fun j : ℕ => f (j / (m : ℝ)))
      (fun j : ℕ => j / (m : ℝ)) n i = 0 := by
    intro n
    induction n with
    | zero =>
      intro i
      exact if_neg (by simpa using (hr.ne_rational i m).symm)
    | succ n ih => simp [dividedDifference, ih]
  obtain ⟨p,hp,hv⟩ := h 0 f (by simpa using fun m (_ : 0 < m) => vanish m m 0)
  rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)] at hv
  simp only [Polynomial.eval_C] at hv
  have := (hv 0 ⟨le_rfl,zero_le_one⟩).symm.trans (hv r ⟨h0.le,h1.le⟩)
  simp [f, h0.ne] at this
