import OMAStatements.S_oeis_a357057

open OMA.S_oeis_a357057

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357057.main) := by
  rintro ⟨m, p, hp, _, pattern⟩
  have hfirst : term 1 = p 0 := by simpa [blockStart, primeStart] using (pattern 0).1
  have hthird : term 3 = p 1 := by
    cases m with
    | zero => simpa [blockStart, primeStart] using (pattern 1).1
    | succ m => simpa [blockStart, primeStart] using (pattern 0).2.2 0 (by omega)
  have hrepeated : term 1 = term 3 := by decide +kernel
  exact (ne_of_lt (hp (show 0 < 1 by decide))) (hfirst.symm.trans (hrepeated.trans hthird))
