import OMAStatements.S_arxiv_1801_02370
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_02370.main := fun n =>
  let ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (n + 1)
  ⟨p, hp, Nat.lt_of_succ_le hge⟩
