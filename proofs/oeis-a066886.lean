import OMAStatements.S_oeis_a066886
open Finset

open OMA.S_oeis_a066886

lemma sumIndices (n : ℕ) :
    2 * (∑ i : Fin n, i.1) + n = n ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith

lemma transversal (p : ℕ) (σ : Equiv.Perm (Fin p)) :
    2 * (∑ i, entry p i (σ i)) = p * (p ^ 2 + 1) := by
  simp only [entry, sum_add_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [Equiv.sum_comp σ (fun i : Fin p => i.1)]
  nlinarith [sumIndices p, congrArg (p * ·) (sumIndices p)]

theorem OMA.solution : type_of% @OMA.S_oeis_a066886.main := by
  intro p _ σ _
  have h := transversal p σ
  omega
