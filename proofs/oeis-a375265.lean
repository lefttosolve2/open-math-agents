import OMAStatements.S_oeis_a375265

-- Problem: A375265: a(n) = n/3 if n mod 3 = 0; otherwise a(n) = n/2 if n mod 2 = 0; otherwise 3n+1
-- Credit: @markbentzjr
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a375265.main := fun _ => rfl

