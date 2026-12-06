import OMAStatements.S_mo_286280

-- Reduction mo-286280.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_286280_R1

open OMA.S_mo_286280

def H1 : Prop := (∀ (R : Type*) [CommSemiring R] (k n : ℕ) (A : Edge (k+1) n → R),
      permanent A = ∑ p : Fin k → Equiv.Perm (Fin n), ∏ i, A (row p i))

def H2 : Prop := (∀ (R : Type*) [CommSemiring R] (r n : ℕ) (A : Edge r n → R)
      (q : Equiv.Perm (Fin r)) (p : Fin r → Equiv.Perm (Fin n)),
      permanent (fun x => A (fun j => p j (x (q j)))) = permanent A)

def H3 : Prop := (∀ (R : Type*) [CommSemiring R] (n : ℕ) (B : Fin n → Fin n → R),
      permanent (fun x : Edge 2 n => B (x 0) (x 1)) =
        ∑ p : Equiv.Perm (Fin n), ∏ i, B i (p i))

def H4 : Prop := (∀ (k n : ℕ) (M : Edge k n → Fin n), Latin M ↔
      ∀ j x, Function.Bijective (fun v => M (Function.update x j v))) ∧ (∀ (R : Type*) [CommSemiring R] (k n : ℕ) (A : Edge (k+1) n → R) (c : R),
      latinPermanent (fun x => c * A x) = c^(n^k) * latinPermanent A ∧
      permanent (fun x => c * A x) = c^n * permanent A) ∧ (∀ (k n : ℕ) (M : Edge k n → Fin n), Latin M →
      (graph M).card = n^k ∧ (2 ≤ k → 2 ≤ n → ¬ Perfect (graph M)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_286280.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_286280_R1
