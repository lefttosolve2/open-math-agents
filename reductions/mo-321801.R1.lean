import OMAStatements.S_mo_321801

-- Reduction mo-321801.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_321801_R1

open OMA.S_mo_321801

def H1 : Prop := (∀ (X : Type) (k : ℕ) (Q : KQuasigroup X k), 1 ≤ k →
      (∀ u v, Q.mul u (Q.ldiv u v) = v) ∧
      (∀ u v, Q.ldiv u (Q.mul u v) = v) ∧
      (∀ r : Fin k, IsReversibleOp (fun x : Fin (k + 1) → X => Q.S r (x 0) (fun j => x j.succ))) ∧
      (∀ r : Fin k, IsReversibleOp (fun x : Fin (k + 1) → X => Q.T r (x 0) (fun j => x j.succ))) ∧
      (∀ r : Fin k, IsReversibleOp (fun x : Fin (2 * k) → X =>
        Q.Gamma r (fun j => x ⟨j.1, by omega⟩) (fun j => x ⟨k + j.1, by omega⟩))))

def H2 : Prop := (∀ (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ),
      1 ≤ k → 1 ≤ n →
      (∀ i j, A i j = 0 ∨ A i j = 1) →
      A ^ k = allOnesMat (Fin n) →
      ∃ m : ℕ, 1 ≤ m ∧
        (∀ i, ∑ j, A i j = m) ∧
        (∀ j, ∑ i, A i j = m) ∧
        n = m ^ k)

def H3 : Prop := (∀ (k m : ℕ) (Q : KQuasigroup (Fin m) k),
      1 ≤ k → 1 ≤ m →
      (∀ u v, assocMat Q u v = 0 ∨ assocMat Q u v = 1) ∧
      assocMat Q ^ k = allOnesMat (Fin k → Fin m))

def H4 : Prop := (∀ (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ),
      1 ≤ k → 1 ≤ n →
      (∀ i j, A i j = 0 ∨ A i j = 1) →
      A ^ k = allOnesMat (Fin n) →
      ∃ (m : ℕ) (_ : 1 ≤ m) (e : (Fin k → Fin m) ≃ Fin n) (Q : KQuasigroup (Fin m) k),
        n = m ^ k ∧ ∀ u v, assocMat Q u v = A (e u) (e v)) ∧ (∀ (k m : ℕ), 1 ≤ k → 1 ≤ m →
      Nonempty (KQuasigroup (Fin m) k) ∧
      ∃ A : Matrix (Fin (m ^ k)) (Fin (m ^ k)) ℕ,
        (∀ i j, A i j = 0 ∨ A i j = 1) ∧ A ^ k = allOnesMat (Fin (m ^ k)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_321801.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_321801_R1
