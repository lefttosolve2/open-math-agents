import Mathlib

namespace OMA.S_mo_377532

noncomputable def matAct (n m : ℕ) (g : Matrix (Fin n) (Fin n) ℂ)
    (h : Matrix (Fin m) (Fin m) ℂ) :
    MvPolynomial (Fin n × Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin n × Fin m) ℂ :=
  MvPolynomial.aeval fun p =>
    ∑ a : Fin n, ∑ b : Fin m, (g a p.1 * h b p.2) • MvPolynomial.X (a, b)

def IsUpperUnitriangular {k : ℕ} (u : Matrix (Fin k) (Fin k) ℂ) : Prop :=
  (∀ i j : Fin k, j < i → u i j = 0) ∧ (∀ i : Fin k, u i i = 1)

def IsHighestWeightVector (n m : ℕ) (P : MvPolynomial (Fin n × Fin m) ℂ) : Prop :=
  P ≠ 0 ∧
    (∀ (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (h : Matrix.GeneralLinearGroup (Fin m) ℂ),
      IsUpperUnitriangular g.1 → IsUpperUnitriangular h.1 → matAct n m g.1 h.1 P = P) ∧
    (∀ (d₁ : Fin n → ℂˣ) (d₂ : Fin m → ℂˣ),
      ∃ χ : ℂ, matAct n m (Matrix.diagonal fun i => (d₁ i : ℂ))
        (Matrix.diagonal fun j => (d₂ j : ℂ)) P = χ • P)

noncomputable def prinMinor (n m k : ℕ) (hk : k ≤ min n m) :
    MvPolynomial (Fin n × Fin m) ℂ :=
  Matrix.det fun i j : Fin k =>
    MvPolynomial.X
      (⟨i.val, lt_of_lt_of_le i.isLt (le_trans hk (min_le_left n m))⟩,
       ⟨j.val, lt_of_lt_of_le j.isLt (le_trans hk (min_le_right n m))⟩)

theorem main :
    ∀ (n m : ℕ) (P : MvPolynomial (Fin n × Fin m) ℂ),
      IsHighestWeightVector n m P ↔
        ∃ (c : ℂ) (_ : c ≠ 0) (a : Fin (min n m) → ℕ),
          P = c • ∏ k : Fin (min n m),
            (prinMinor n m (k.val + 1) (Nat.succ_le_of_lt k.isLt)) ^ (a k) := by
  sorry

end OMA.S_mo_377532
