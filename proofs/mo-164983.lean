import OMAStatements.S_mo_164983

open OMA.S_mo_164983


theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ h
  have h4 : Nat.card G = 2 ^ 2 := by
    rw [h]
    norm_num
  constructor
  · by_cases hc : IsCyclic G
    · exact Or.inl hc
    · right
      refine ⟨h, ?_⟩
      exact (not_isCyclic_iff_exponent_eq_prime (p := 2) Nat.prime_two h4).mp hc
  · intro hboth
    exact hboth.2.not_isCyclic hboth.1
