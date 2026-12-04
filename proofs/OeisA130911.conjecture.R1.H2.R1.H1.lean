import OMAReductions.R_OeisA130911_conjecture_R1_H2_R1

-- Step OeisA130911.conjecture.R1.H2.R1.H1: hypothesis H1 of reduction OeisA130911.conjecture.R1.H2.R1
-- Credit: @brennanmceachran
-- H1 := (∀ n : ℕ, 1000000 < n →     n ≤ 2 * ((Finset.Ico 4 n).filter       (fun i => (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1)).card + 4) →   (∀ n : ℕ, 1000000 < n → OeisA130911.a n ≥ 0)

-- The initial value is the upstream OeisA130911.a_4. The reduction is PR #135748.
open Finset OeisA130911

private theorem signed_count {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    (∑ i ∈ s, if P i then (1 : ℤ) else -1) = 2 * ((s.filter P).card : ℤ) - s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    by_cases h : P x <;> simp [hx, h, Finset.filter_insert, ih] <;> omega

private theorem oddTail
    (h : ∀ n : ℕ, 1000000 < n →
      n ≤ 2 * ((Finset.Ico 4 n).filter
        (fun i => (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1)).card + 4) :
    ∀ n : ℕ, 1000000 < n → a n ≥ 0 := by
  intro n hn
  have hn4 : 4 ≤ n := by omega
  have splitSum := Finset.sum_range_add_sum_Ico
    (fun i => signWeight (Nat.nth Nat.Prime i)) hn4
  change a 4 + _ = a n at splitSum
  rw [a_4, zero_add] at splitSum
  rw [← splitSum]
  unfold signWeight
  rw [signed_count, Nat.card_Ico]
  have hc := h n hn
  omega

theorem OMA.solution : OMA.R_OeisA130911_conjecture_R1_H2_R1.H1 := by
  exact oddTail

