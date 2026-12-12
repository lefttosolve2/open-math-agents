import OMAReductions.R_oeis_a377808_R1

/-!
# Proof of Step oeis-a377808.R1.H1

Proves the two closed-form arithmetic-progression sum identities over `Finset.Icc 1 N` and
`Finset.Ioc N p` by elementary induction and exact division by `2`.

Credit: @josephabickel
-/

namespace OeisA377808R1H1

private lemma two_mul_sum_Icc (N : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 N, i = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    linarith

private lemma two_mul_sum_Ioc (N k : ℕ) :
    2 * ∑ i ∈ Finset.Ioc N (N + k), i = k * (2 * N + k + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hle : N ≤ N + m := Nat.le_add_right N m
    have hEq : N + (m + 1) = (N + m) + 1 := by omega
    rw [hEq, Finset.sum_Ioc_succ_top hle]
    linarith

end OeisA377808R1H1

theorem OMA.solution : OMA.R_oeis_a377808_R1.H1 := by
  intro N p hNp
  constructor
  · have h := OeisA377808R1H1.two_mul_sum_Icc N
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNp
    have h := OeisA377808R1H1.two_mul_sum_Ioc N k
    have hsub : N + k - N = k := Nat.add_sub_cancel_left N k
    have hadd : N + k + N + 1 = 2 * N + k + 1 := by omega
    rw [hsub, hadd]
    omega
