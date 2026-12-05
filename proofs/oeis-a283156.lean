import OMAStatements.S_oeis_a283156

open OMA.S_oeis_a283156

private theorem noWitness :
    ∀ p q : Fin 7, p.val.Prime → q.val.Prime →
      7 = p.val + q.val + 1 → s (p.val * q.val) ≠ 7 := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283156.main) := by
  intro h
  obtain ⟨p, q, hp, hq, hs, hsum⟩ := h 7 (by decide)
  exact noWitness ⟨p, by omega⟩ ⟨q, by omega⟩ hp hq hsum hs.symm
