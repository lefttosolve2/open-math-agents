import OMAStatements.S_oeis_a267882

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #30469.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267882.main) :=
  fun h => absurd (h.1 5) (by decide +kernel)
