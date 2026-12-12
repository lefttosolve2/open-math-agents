import OMAStatements.S_mse_2678025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2678025.main := by
  intro n
  have h1 : Nat.factorial n = ∏ i ∈ Finset.range n, (i + 1) :=
    (Finset.prod_range_add_one_eq_factorial n).symm
  have h2 : Nat.factorial n = ∏ i ∈ Finset.range n, (n - i) := by
    rw [h1, ← Finset.prod_range_reflect]
    apply Finset.prod_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    omega
  calc n ^ n = ∏ _i ∈ Finset.range n, n := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range n, ((i + 1) * (n - i)) := by
      apply Finset.prod_le_prod (fun i _ => Nat.zero_le _)
      intro i hi
      have hi := Finset.mem_range.mp hi
      obtain ⟨j, hj⟩ : ∃ j, n = i + 1 + j := ⟨n - i - 1, by omega⟩
      rw [hj, show i + 1 + j - i = j + 1 by omega]
      nlinarith [Nat.zero_le (i * j)]
    _ = Nat.factorial n ^ 2 := by
      rw [Finset.prod_mul_distrib, ← h1, ← h2, sq]
