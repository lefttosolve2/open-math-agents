import OMAStatements.S_mo_212568
import Mathlib.Tactic

open OMA.S_mo_212568
namespace MatrixParityCount

private def accepts {n t : ℕ} (p : ℕ) (c : Fin n → ℕ) (s : Finset ℕ)
    (A : Fin t → Row n) : Prop :=
  let C := fun j => c j + ∑ i, bit (A i) j
  (∀ j, C j ∉ s ∧ ∀ i, C j ≠ (A i).card) ∧ (∑ j, C j) % 2 = p

private lemma insertRow {n t : ℕ} (p : ℕ) (c : Fin n → ℕ) (s : Finset ℕ)
    (r : Row n) (A : Fin t → Row n) :
    accepts p c s (Fin.cons r A) ↔
      accepts p (fun j => c j + bit r j) (insert r.card s) A := by
  simp only [accepts, Fin.sum_univ_succ (n := t), Fin.cons_zero, Fin.cons_succ,
    Fin.forall_fin_succ (n := t), Finset.mem_insert, not_or, Nat.add_assoc]
  grind

private lemma evalCount {n : ℕ} (p t : ℕ) (c : Fin n → ℕ) (s : Finset ℕ) :
    count n p t c s = ∑ A : Fin t → Row n, @ite ℕ (accepts p c s A)
      (Classical.propDecidable _) 1 0 := by
  classical
  induction t generalizing c s with
  | zero => simp [count, accepts]
  | succ t ih =>
    rw [count, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => Row n)),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro r _
    rw [ih]
    apply Finset.sum_congr rfl
    intro A _
    change (if accepts p _ _ A then 1 else 0) =
      (if accepts p c s (Fin.cons r A) then 1 else 0)
    rw [insertRow]

private lemma rowTotal {n : ℕ} (r : Row n) : (∑ j, bit r j) = r.card := by
  simp [bit]

end MatrixParityCount

open MatrixParityCount
theorem OMA.solution : type_of% @OMA.S_mo_212568.main := by
  classical
  intro n p
  rw [evalCount]
  unfold tally
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro A _
  have htotal : (∑ j, ∑ i, bit (A i) j) = ∑ i, (A i).card := by
    rw [Finset.sum_comm]
    simp_rw [rowTotal]
  have h : good A p ↔ accepts p (fun _ => 0) ∅ A := by
    simp only [good, accepts, Nat.zero_add, Finset.notMem_empty, not_false_eq_true,
      true_and, htotal]
    exact and_congr_left fun _ => ⟨fun z j i => (z i j).symm, fun z i j => (z j i).symm⟩
  simp only [h]
