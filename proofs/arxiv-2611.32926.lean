import OMAStatements.S_arxiv_2611_32926

namespace OMA.P_arxiv_2611_32926

open OMA.S_arxiv_2611_32926

private lemma prefixStep (n k : ℕ) (x : ℚ) :
    binomialPrefix (n + 1) (k + 1) (x - 1) =
      ((n + 1).choose (k + 1) : ℚ) + x * binomialPrefix n k (x - 1) := by
  let y := x - 1
  change binomialPrefix (n + 1) (k + 1) y = _ + x * binomialPrefix n k y
  have hshift :
      y * binomialPrefix n k y = y ^ (k + 1) +
        ∑ j ∈ Finset.range k, ((n + 1).choose (j + 1) : ℚ) * y ^ (k - 1 - j) * y := by
    rw [binomialPrefix, Finset.sum_range_succ', mul_add, Finset.mul_sum]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    rw [add_comm, ← pow_succ']
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [show k - (j + 1) = k - 1 - j by omega]
    ring
  have htop :
      (∑ j ∈ Finset.range (k + 1), ((n + 1).choose (j + 1) : ℚ) * y ^ (k - j)) =
      ((n + 1).choose (k + 1) : ℚ) + y * binomialPrefix n k y - y ^ (k + 1) := by
    rw [Finset.sum_range_succ, hshift]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hsum :
        (∑ j ∈ Finset.range k, ((n + 1).choose (j + 1) : ℚ) * y ^ (k - j)) =
        ∑ j ∈ Finset.range k, ((n + 1).choose (j + 1) : ℚ) * y ^ (k - 1 - j) * y := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show k - j = k - 1 - j + 1 by omega, pow_succ]
      ring
    rw [hsum]
    ring
  rw [binomialPrefix, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    Nat.add_sub_add_right]
  simp_rw [Nat.choose_succ_succ' (n + 1), Nat.cast_add, add_mul]
  rw [Finset.sum_add_distrib, htop]
  change binomialPrefix n k y + _ + _ = _
  dsimp [y]
  ring

private lemma diagonalStep (n k : ℕ) (x : ℚ) :
    diagonal (n + 1) (k + 1) x = ((n + 1).choose (k + 1) : ℚ) + x * diagonal n k x := by
  rw [diagonal, Finset.sum_range_succ']
  simp only [Nat.add_sub_add_right, Nat.sub_zero, pow_zero, mul_one, diagonal, Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

private lemma reflection (n k : ℕ) (hk : k ≤ n) (x : ℚ) :
    binomialPrefix n k (x - 1) = diagonal n k x := by
  induction k generalizing n with
  | zero => simp [binomialPrefix, diagonal]
  | succ k ih =>
      cases n with
      | zero => omega
      | succ n =>
          rw [prefixStep, diagonalStep, ih n (by omega)]

private lemma incomplete (n k : ℕ) (hk : k ≤ n) :
    (∑ j ∈ Finset.range (k + 1), (n + 1).choose j) =
      ∑ j ∈ Finset.range (k + 1), (n - j).choose (k - j) * 2 ^ j := by
  have h := reflection n k hk 2
  norm_num [binomialPrefix, diagonal] at h
  exact_mod_cast h

lemma corollary :
    (∀ n k : ℕ, k ≤ n →
      binomialPrefix n k (-1 / 2) = diagonal n k (1 / 2) ∧
      (∑ j ∈ Finset.range (k + 1), (n + 1).choose j) =
        ∑ j ∈ Finset.range (k + 1), (n - j).choose (k - j) * 2 ^ j) ∧
    (∀ n : ℕ,
      (∑ j ∈ Finset.range (n + 1), (n + j).choose j * 2 ^ (n - j)) = 2 ^ (2 * n) ∧
      (∑ j ∈ Finset.range (n + 1), (n + j).choose n * 2 ^ (n - j)) = 2 ^ (2 * n)) := by
  constructor
  · intro n k hk
    refine ⟨?_, incomplete n k hk⟩
    convert reflection n k hk (1 / 2) using 1 <;> norm_num
  · intro n
    have h : (∑ j ∈ Finset.range (n + 1), (2 * n - j).choose (n - j) * 2 ^ j) = 2 ^ (2 * n) := by
      rw [← incomplete (2 * n) n (by omega), Nat.sum_range_choose_halfway, pow_mul]
      rfl
    rw [← Finset.sum_range_reflect (fun j => (2 * n - j).choose (n - j) * 2 ^ j)] at h
    simp only [Nat.add_sub_cancel] at h
    constructor
    · refine (Finset.sum_congr rfl fun j hj => ?_).trans h
      rw [Finset.mem_range] at hj
      rw [show 2 * n - (n - j) = n + j by omega, show n - (n - j) = j by omega]
    · refine (Finset.sum_congr rfl fun j hj => ?_).trans h
      rw [Finset.mem_range] at hj
      rw [show 2 * n - (n - j) = n + j by omega, show n - (n - j) = j by omega]
      rw [Nat.choose_symm_add]

end OMA.P_arxiv_2611_32926

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32926.main :=
  OMA.P_arxiv_2611_32926.corollary