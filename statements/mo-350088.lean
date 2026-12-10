import Mathlib

namespace OMA.S_mo_350088

/-!
MathOverflow 350088: Can one Gershgorin circle (only) contain all eigenvalues, when the
other circles are not contained in it
https://mathoverflow.net/questions/350088

1. Gershgorin's circle theorem: every eigenvalue of an `n × n` complex matrix `A` lies in
   at least one Gershgorin disk `D_i(A) = {z | ‖z - A i i‖ ≤ ∑_{j ≠ i} ‖A i j‖}`.
2. Affirmative answer to MO 350088: there exists a `2 × 2` complex matrix `A` having at
   least one eigenvalue such that all eigenvalues of `A` lie in `D_0(A)`, no eigenvalue
   lies in `D_1(A)`, and `D_1(A)` is not contained in `D_0(A)`.
-/

def gershgorinDisk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : Set ℂ :=
  {z : ℂ | ‖z - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖}

def IsEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) : Prop :=
  ∃ v : Fin n → ℂ, v ≠ 0 ∧ A.mulVec v = lam • v

theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ),
      IsEigenvalue A lam → ∃ i : Fin n, lam ∈ gershgorinDisk A i) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      (∃ lam : ℂ, IsEigenvalue A lam) ∧
      (∀ lam : ℂ, IsEigenvalue A lam → lam ∈ gershgorinDisk A 0 ∧ lam ∉ gershgorinDisk A 1) ∧
      ¬ (gershgorinDisk A 1 ⊆ gershgorinDisk A 0)) := by
  sorry

end OMA.S_mo_350088
