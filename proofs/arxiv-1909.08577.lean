import OMAStatements.S_arxiv_1909_08577
import Mathlib

/-! Proof. Either hypothesis makes `P = D d` idempotent (`D d D d = D d`), and `V = P D (1 - P)`.
Then `V V = 0` because `(1 - P) P = 0`, `V d V = V` because `(1 - P) d = d` (as `d d = 0`),
`d V d = d D d D d = d` when `d D d = d`, and `V = D` when `D D = 0` and `D d D = D`.
The identities are checked by normalizing products with these rewriting rules. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08577.main := by
  intro R _ d D hdd hcase V
  have hdd' : ∀ x, d * (d * x) = 0 := fun x => by rw [← mul_assoc, hdd, zero_mul]
  have hP : ∀ x, D * (d * (D * (d * x))) = D * (d * x) := by
    intro x
    rcases hcase with h | h
    · calc D * (d * (D * (d * x))) = D * ((d * D * d) * x) := by simp only [mul_assoc]
        _ = D * (d * x) := by rw [h]
    · calc D * (d * (D * (d * x))) = (D * d * D) * (d * x) := by simp only [mul_assoc]
        _ = D * (d * x) := by rw [h]
  have hP0 : D * (d * (D * d)) = D * d := by simpa using hP 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [V, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hP, hP0, hdd, hdd']
    noncomm_ring
  · simp only [V, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hP, hP0, hdd, hdd', mul_zero,
      sub_zero]
  · intro h
    have h' : ∀ x, d * (D * (d * x)) = d * x := fun x => by
      calc d * (D * (d * x)) = (d * D * d) * x := by simp only [mul_assoc]
        _ = d * x := by rw [h]
    have h0 : d * (D * d) = d := by simpa [mul_assoc] using h
    simp only [V, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hP, hP0, hdd, hdd', h', h0,
      mul_zero, sub_zero]
  · intro hDD hDdD
    have hDD' : ∀ x, D * (D * x) = 0 := fun x => by rw [← mul_assoc, hDD, zero_mul]
    have hDdD' : ∀ x, D * (d * (D * x)) = D * x := fun x => by
      calc D * (d * (D * x)) = (D * d * D) * x := by simp only [mul_assoc]
        _ = D * x := by rw [hDdD]
    have h0 : D * (d * D) = D := by simpa [mul_assoc] using hDdD
    simp only [V, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hDdD', h0, hDD, hDD', zero_mul,
      mul_zero, sub_zero]
