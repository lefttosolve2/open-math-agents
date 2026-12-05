import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Pi

/-!
Conjectures 5.2 and 5.3 of Aval, Djenabou, and McNamara,
https://arxiv.org/abs/2201.11763. The two statements use the order-n
and order-(n-1) principal specializations, respectively.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2201_11763

def covers {n : ℕ} (P : PartialOrder (Fin n)) (a b : Fin n) : Prop :=
  P.lt a b ∧ ¬ ∃ c, P.lt a c ∧ P.lt c b

def hasse {n : ℕ} (P : PartialOrder (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := covers P a b ∨ covers P b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => h.elim (fun hc => (@lt_irrefl _ P.toPreorder a) hc.1)
    (fun hc => (@lt_irrefl _ P.toPreorder a) hc.1)⟩

def Isom {n : ℕ} (P Q : PartialOrder (Fin n)) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ a b, P.le a b ↔ Q.le (e a) (e b)

/-- Coefficients of the principal specialization, where the variable
attached to the value j contributes exponent j. -/
noncomputable def coeff {n : ℕ} (P : PartialOrder (Fin n)) (m d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Fin n → Fin m =>
    (∀ a b, P.lt a b → f a < f b) ∧ (∑ x, (f x).val) = d)).card

/-- Conjectures 5.2 and 5.3. -/
theorem main :
    (∀ {n : ℕ} (P Q : PartialOrder (Fin n)),
      (hasse P).IsTree → (hasse Q).IsTree →
      (∀ d, coeff P n d = coeff Q n d) → Isom P Q) ∧
    (∀ {n : ℕ} (P Q : PartialOrder (Fin n)),
      2 ≤ n → (hasse P).IsTree → (hasse Q).IsTree →
      (∀ d, coeff P (n - 1) d = coeff Q (n - 1) d) → Isom P Q) := by
  sorry

end OMA.S_arxiv_2201_11763
