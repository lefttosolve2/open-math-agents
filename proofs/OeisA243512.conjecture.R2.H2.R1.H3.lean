import OMAReductions.R_OeisA243512_conjecture_R2_H2_R1

open scoped ArithmeticFunction.sigma

-- Credit: @phigrosgame
-- Since m > 1, σ 1 m ≥ m + 1, and the geometric sum is at least p ^ e, so the witness
-- equation forces p ^ e ≤ n * gcd-part ≤ n * (m * σ 1 m).
theorem OMA.solution : OMA.R_OeisA243512_conjecture_R2_H2_R1.H3 := by
  intro n m p e hm hp he heq
  dsimp only at heq
  have hs1 : m + 1 ≤ σ 1 m := by
    have h1 : (1 : ℕ) ∈ m.divisors := by simp; omega
    have h2 : m ∈ m.divisors := by simp; omega
    have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [ArithmeticFunction.sigma_one_apply]
    calc m + 1 = ∑ d ∈ ({1, m} : Finset ℕ), d := by
          rw [Finset.sum_pair (by omega)]; ring
      _ ≤ ∑ d ∈ m.divisors, d := Finset.sum_le_sum_of_subset hsub
  have hu1 : p ^ e ≤ ∑ j ∈ Finset.range (e + 1), p ^ j :=
    Finset.single_le_sum (f := fun j => p ^ j) (fun _ _ => Nat.zero_le _)
      (Finset.self_mem_range_succ e)
  have hspos : 0 < σ 1 m := by omega
  have hg1 : m.gcd (σ 1 m * ∑ j ∈ Finset.range (e + 1), p ^ j) ≤ m :=
    Nat.gcd_le_left _ (by omega)
  have hg2 : (p ^ e).gcd (σ 1 m) ≤ σ 1 m := Nat.gcd_le_right _ hspos
  have hG := Nat.mul_le_mul hg1 hg2
  have hprod : (m + 1) * p ^ e ≤ σ 1 m * ∑ j ∈ Finset.range (e + 1), p ^ j :=
    Nat.mul_le_mul hs1 hu1
  have key : p ^ e ≤ n * (m.gcd (σ 1 m * ∑ j ∈ Finset.range (e + 1), p ^ j) *
      (p ^ e).gcd (σ 1 m)) := by
    nlinarith
  calc p ^ e ≤ _ := key
    _ ≤ n * (m * σ 1 m) := Nat.mul_le_mul_left n hG
    _ = n * m * σ 1 m := by ring
