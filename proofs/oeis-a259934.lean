import OMAStatements.S_oeis_a259934

open OMA.S_oeis_a259934

theorem OMA.solution : type_of% @OMA.S_oeis_a259934.main := by
  intro a _ha0 hrec k hap
  have h₁ : a (k + 1) = a k + d (a (k + 1)) := by
    have h := hrec (k + 1) (by omega)
    have he : k + 1 - 1 = k := by omega
    rw [he] at h
    exact h
  have h₂ : a (k + 2) = a (k + 1) + d (a (k + 2)) := by
    have h := hrec (k + 2) (by omega)
    have he : k + 2 - 1 = k + 1 := by omega
    rw [he] at h
    exact h
  have h₃ : a (k + 2) = a (k + 1) + d (a (k + 1)) := by
    omega
  have hd : d (a (k + 2)) = d (a (k + 1)) := by
    omega
  calc
    d (a (k + 1) + d (a (k + 1))) = d (a (k + 2)) := congrArg d h₃.symm
    _ = d (a (k + 1)) := hd
