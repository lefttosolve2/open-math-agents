import OMAStatements.S_mo_455928

open OMA.S_mo_455928
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_455928.main := by
  classical
  intro m k r hr
  constructor
  · simp [Edges, pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  intro s hL hR
  have hsum : (∑ i, leftDeg s i) = ∑ j, rightDeg s j := by
    simp only [leftDeg, rightDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hcount {α : Type} [Fintype α] (f : α → ℕ) (h : ∀ a, f a = 0 ∨ f a = r) :
      (∑ a, f a) = (Finset.univ.filter (fun a => 0 < f a)).card * r := by
    rw [← Finset.sum_const_nat (m := r) (s := Finset.univ.filter (fun a => 0 < f a)) (f := fun _ => r) (by simp)]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    rcases h a with h | h <;> simp [h, hr]
  rw [hcount _ hL, hcount _ hR] at hsum
  have heq := Nat.eq_of_mul_eq_mul_right hr hsum
  have hle := (Finset.univ.filter (fun i => 0 < leftDeg s i)).card_le_univ
  simp only [Fintype.card_fin] at hle
  omega
