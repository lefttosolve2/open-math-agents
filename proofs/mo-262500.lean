import OMAStatements.S_mo_262500
import Mathlib

open scoped BigOperators

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  have h : (n + 1).choose 2 = n.choose 1 + n.choose 2 := by
    have := Nat.choose_succ_succ n 1
    simpa using this
  rw [h, Nat.choose_one_right]
  omega

private lemma choose_two_add_le (x y : ℕ) : x.choose 2 + y.choose 2 ≤ (x + y).choose 2 := by
  induction y with
  | zero =>
      have h0 : (0 : ℕ).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by norm_num)
      simp [h0]
  | succ y ih =>
      have hxy : x + (y + 1) = (x + y) + 1 := by omega
      rw [choose_two_succ y, hxy, choose_two_succ (x + y)]
      omega

private lemma sum_choose_two_le (q : ℕ) :
    ∀ a : Fin q → ℕ, ∑ j : Fin q, (a j).choose 2 ≤ (∑ j : Fin q, a j).choose 2 := by
  induction q with
  | zero => intro a; simp
  | succ q ih =>
      intro a
      have h1 : ∑ j : Fin (q + 1), (a j).choose 2
          = (a 0).choose 2 + ∑ j : Fin q, (a j.succ).choose 2 :=
        Fin.sum_univ_succ (fun j => (a j).choose 2)
      have h2 : ∑ j : Fin (q + 1), a j = a 0 + ∑ j : Fin q, a j.succ :=
        Fin.sum_univ_succ a
      rw [h1, h2]
      calc (a 0).choose 2 + ∑ j : Fin q, (a j.succ).choose 2
          ≤ (a 0).choose 2 + (∑ j : Fin q, a j.succ).choose 2 :=
              Nat.add_le_add_left (ih (fun j => a j.succ)) _
        _ ≤ (a 0 + ∑ j : Fin q, a j.succ).choose 2 := choose_two_add_le (a 0) _

theorem OMA.solution : type_of% @OMA.S_mo_262500.main := by
  intro n q i hq hi hsum
  let a : Fin q → ℕ := fun j => i j - 1
  have hai : ∀ j, a j + 1 = i j := fun j => Nat.sub_add_cancel (hi j)
  have hsum_a : (∑ j : Fin q, a j) + q = n := by
    have h1 : ∑ j : Fin q, (a j + 1) = n := by
      rw [← hsum]
      exact Finset.sum_congr rfl (fun j _ => hai j)
    rw [Finset.sum_add_distrib] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    omega
  have hnq : n - q = ∑ j : Fin q, a j := by omega
  calc ∑ j : Fin q, (i j).choose 2
      = ∑ j : Fin q, (a j + 1).choose 2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hai j]
    _ = ∑ j : Fin q, ((a j).choose 2 + a j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [choose_two_succ]
    _ = (∑ j : Fin q, (a j).choose 2) + ∑ j : Fin q, a j := by
          rw [Finset.sum_add_distrib]
    _ ≤ (∑ j : Fin q, a j).choose 2 + ∑ j : Fin q, a j :=
          Nat.add_le_add_right (sum_choose_two_le q a) _
    _ = ((∑ j : Fin q, a j) + 1).choose 2 := by rw [choose_two_succ]
    _ = (n - q + 1).choose 2 := by rw [hnq]
