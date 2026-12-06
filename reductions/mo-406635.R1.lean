import OMAStatements.S_mo_406635

-- Reduction mo-406635.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_406635_R1

open OMA.S_mo_406635

def H1 : Prop := ∀ (n : ℕ) {R : Type*} [CommRing R] (P : Matrix (Fin n) (Fin n) R), P * P = P →
      (∀ k : Fin (n + 1), rankIdempotent P k ^ 2 = rankIdempotent P k)

def H2 : Prop := ∀ (n : ℕ) {R : Type*} [CommRing R] (P : Matrix (Fin n) (Fin n) R), (∀ j k : Fin (n + 1), j ≠ k → rankIdempotent P j * rankIdempotent P k = 0)

def H3 : Prop := ∀ (n : ℕ) {R : Type*} [CommRing R] (P : Matrix (Fin n) (Fin n) R), (∑ k : Fin (n + 1), rankIdempotent P k = 1)

def H4 : Prop := ∀ (n : ℕ) {R : Type*} [CommRing R] (P : Matrix (Fin n) (Fin n) R), ((Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R)) +
          P.map (Polynomial.C : R →+* Polynomial R)).det =
        ∑ k : Fin (n + 1),
          Polynomial.C (rankIdempotent P k) * (Polynomial.X + 1) ^ k.val *
            Polynomial.X ^ (n - k.val)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_406635.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_406635_R1
