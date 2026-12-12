import OMAStatements.S_mo_99979
open Polynomial

 theorem OMA.solution : type_of% @OMA.S_mo_99979.main := by
  let b := fun j : ℤ =>
    (Polynomial.bernoulli j.toNat).map (algebraMap ℚ ℝ)
  let p := fun s : ℝ =>
    C (1 - (s - (⌊s⌋ : ℤ))) * b ⌊s⌋ +
    C (s - (⌊s⌋ : ℤ)) * b (⌊s⌋ + 1)
  refine ⟨fun s x => (p s).eval x, ?_, ?_⟩
  · intro n x
    simp [p, b, Int.floor_natCast]
  · intro s
    exact ⟨p s, fun x => rfl⟩
