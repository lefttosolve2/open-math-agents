import OMAReductions.R_Erdos7_erdos_7_R2_H1_R1

/-!
Disproof of `OMA.R_Erdos7_erdos_7_R2_H1_R1.H2`.

Counterexample: `M = 7`, `p = 3`, `q = 5`, `h1 = h2 = 0`.
The unique non-unit divisor of `M` makes both budget inequalities hold.
The covering conclusion then supplies a missed integer `z` together with a
total covering of `ℤ`. At that same `z` the covering disjunction is empty:
the divisor branch contradicts the missed-integer predicate, and both
`Fin 0` branches are impossible.
-/

theorem OMA.disproof : ¬OMA.R_Erdos7_erdos_7_R2_H1_R1.H2 := by
  intro h
  have hcard : 0 < ((7 : ℕ).divisors.erase 1).card := by decide
  obtain ⟨_, _, _, ⟨z, missed⟩, covered⟩ :=
    h 7 3 5 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨3, by decide⟩ (by decide) (by decide) (by simpa using hcard) (by simpa using hcard)
  rcases covered z with ⟨d, hd, hit⟩ | ⟨i, _⟩ | ⟨j, _⟩
  · exact missed d hd hit
  · exact Fin.elim0 i
  · exact Fin.elim0 j
