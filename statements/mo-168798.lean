import Mathlib

namespace OMA.S_mo_168798

open scoped BigOperators

def V {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun i j => x i ^ (j : ℕ)

noncomputable def L {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (i : Fin n) : Polynomial K :=
  Polynomial.C ((Finset.prod (Finset.univ.erase i) (fun m => x i - x m))⁻¹) *
    Finset.prod (Finset.univ.erase i) (fun m => Polynomial.X - Polynomial.C (x m))

noncomputable def Minv {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun j i => (L x i).coeff (j : ℕ)

theorem main :
    ∀ {K : Type*} [Field K] {n : ℕ} (x : Fin n → K),
      Function.Injective x →
        V x * Minv x = (1 : Matrix (Fin n) (Fin n) K) ∧
        Minv x * V x = (1 : Matrix (Fin n) (Fin n) K) := by
  sorry

end OMA.S_mo_168798
