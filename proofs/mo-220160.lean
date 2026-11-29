import OMAStatements.S_mo_220160
import Mathlib

open OMA.S_mo_220160

theorem OMA.solution : type_of% @OMA.S_mo_220160.main := by
  intro N n _ hinj
  have hle : ∀ v, A n v ≤ N := by
    intro v
    unfold A
    have h := Finset.card_le_card_of_injOn (fun p : Fin N × Fin N => p.1)
      (t := (Finset.univ : Finset (Fin N)))
      (s := Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ (n p.1 : ℤ) - n p.2 = v)
      (fun p _ => Finset.mem_univ _) ?_
    · simpa using h
    · intro p hp q hq hpq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
      have h1 : p.1 = q.1 := hpq
      have h2 : (n p.2 : ℤ) = n q.2 := by
        have := hp.2
        have := hq.2
        rw [h1] at *
        omega
      have h3 : p.2 = q.2 := hinj (by exact_mod_cast h2)
      exact Prod.ext h1 h3
  have hsum : ∑ v ∈ diffs n, A n v ≤ N * N := by
    have e := Finset.card_eq_sum_card_image (fun p : Fin N × Fin N => (n p.1 : ℤ) - n p.2)
      (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2)
    have e2 : ∑ v ∈ diffs n, A n v = (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2).card := by
      rw [e]
      unfold diffs A
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.filter_filter]
    rw [e2]
    calc (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2).card
        ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_filter_le _ _
      _ = N * N := by simp
  calc ∑ v ∈ diffs n, A n v ^ 2 = ∑ v ∈ diffs n, A n v * A n v := by
        apply Finset.sum_congr rfl
        intro v _
        ring
    _ ≤ ∑ v ∈ diffs n, N * A n v := Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hle v)
    _ = N * ∑ v ∈ diffs n, A n v := by rw [Finset.mul_sum]
    _ ≤ N * (N * N) := Nat.mul_le_mul_left _ hsum
    _ = N ^ 3 := by ring
