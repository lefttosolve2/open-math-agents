import OMAStatements.S_mo_320517
import Mathlib

namespace OMA.Proof_mo_320517

/-- If `v` is not a square residue modulo some `q > 0`, then `v` is not a square. -/
theorem not_sq_of_mod (v q : ℕ) (hq : 0 < q) (h : ∀ r < q, (r * r) % q ≠ v % q) :
    ¬ IsSquare v := by
  rintro ⟨r, rfl⟩
  exact h (r % q) (Nat.mod_lt _ hq) (Nat.mul_mod r r q).symm

/-- Boolean certificate: some modulus `q < 30` shows that `v` is not a square. -/
def cert (v : ℕ) : Bool :=
  (List.range 30).any fun q => decide (0 < q) && (List.range q).all fun r => (r * r) % q != v % q

theorem not_sq_of_cert (v : ℕ) (h : cert v = true) : ¬ IsSquare v := by
  unfold cert at h
  rw [List.any_eq_true] at h
  obtain ⟨q, -, hq⟩ := h
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at hq
  refine not_sq_of_mod v q hq.1 fun r hr => ?_
  simpa using hq.2 r (List.mem_range.2 hr)

/-- Every pair `2 ≤ y < x ≤ 40` other than `(6, 2)` has a modular non-square certificate. -/
theorem check : ∀ x < 41, ∀ y < x, 2 ≤ y → (x = 6 ∧ y = 2) ∨ cert (x ^ y + y ^ x) = true := by
  decide +kernel

end OMA.Proof_mo_320517

open OMA.Proof_mo_320517 in
theorem OMA.solution : type_of% @OMA.S_mo_320517.main := by
  refine ⟨by norm_num, fun x y hy hyx hx hsq => ?_⟩
  rcases check x (by omega) y hyx hy with h | h
  · exact h
  · exact absurd hsq (not_sq_of_cert _ h)
