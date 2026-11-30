import OMAStatements.S_arxiv_1801_04214
import Mathlib

-- The p = 2 case of the lemma in arXiv:1801.04214 (subsection "Reciprocal study") fails: for p = 2,
-- ρ = 2, m = 5, X = 4, Y = 1 take a = b = 1, so a (1 + 2^2 a) = 5 = m b^2 and X = 2^2 a, but
-- η = 1 + 4 (4 + √5) = 17 + 4 √5 has norm 289 - 80 = 209, so it is not a unit.

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_04214.main) := by
  intro h
  have hsq : Squarefree (5 : ℤ) := (Int.prime_iff_natAbs_prime.2 (by norm_num)).squarefree
  have h1 := (h 2 2 5 4 1 Nat.prime_two le_rfl hsq).2 ⟨1, 1, by norm_num, by norm_num⟩
  rw [Zsqrtd.isUnit_iff_norm_isUnit, Zsqrtd.norm_def, Int.isUnit_iff] at h1
  norm_num at h1
