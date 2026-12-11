import OMAStatements.S_arxiv_2610_26409

-- Credit: @para1lel

namespace OMA.R_arxiv_2610_26409_R1

open OMA.S_arxiv_2610_26409

private def UnaryPreserved (k n : ℕ) (R : Set (Fin n → ℕ)) : Prop :=
  ∀ X : Set (Fin 1 → ℕ), DefExp k n R X → DefBase k X

/-- The number of tuples in `[0,b]^m` is `o(b)`, expressed by bounds with
arbitrarily large integer scaling factors. -/
private def HasSublinearGrowth {m : ℕ} (S : Set (Fin m → ℕ)) : Prop :=
  ∀ c : ℕ, 0 < c → ∃ N : ℕ, ∀ b ≥ N,
    c * Nat.card {x : Fin m → ℕ // x ∈ S ∧ ∀ i, x i ≤ b} ≤ b

/-- Close the base relations and the sublinear relations definable in the expansion under
Boolean operations, substitution of variables, and finite existential quantification. -/
private inductive Generated (k n : ℕ) (R : Set (Fin n → ℕ)) :
    {α : Type} → Set (α → ℕ) → Prop
  | base {α : Type} {S : Set (α → ℕ)} : DefBase k S → Generated k n R S
  | sublinear {m : ℕ} {S : Set (Fin m → ℕ)} :
      DefExp k n R S → HasSublinearGrowth S → Generated k n R S
  | compl {α : Type} {S : Set (α → ℕ)} : Generated k n R S → Generated k n R Sᶜ
  | union {α : Type} {S T : Set (α → ℕ)} :
      Generated k n R S → Generated k n R T → Generated k n R (S ∪ T)
  | relabel {α β : Type} {S : Set (α → ℕ)} (f : α → β) :
      Generated k n R S → Generated k n R ((fun x : β → ℕ => x ∘ f) ⁻¹' S)
  | project {α β : Type} [Finite β] {S : Set ((α ⊕ β) → ℕ)} :
      Generated k n R S → Generated k n R {x : α → ℕ | ∃ y : β → ℕ, Sum.elim x y ∈ S}

private lemma generated_definable (k n : ℕ) (R : Set (Fin n → ℕ))
    (hatom : ∀ (m : ℕ) (S : Set (Fin m → ℕ)), DefExp k n R S → HasSublinearGrowth S → DefBase k S)
    {α : Type} {S : Set (α → ℕ)} (h : Generated k n R S) : DefBase k S := by
  letI := baseStr k
  induction h with
  | base h => exact h
  | sublinear hd hg => exact hatom _ _ hd hg
  | compl _ ih => exact Set.Definable.compl (L := baseL) ih
  | union _ _ ih₁ ih₂ => exact Set.Definable.union (L := baseL) ih₁ ih₂
  | relabel f _ ih => exact Set.Definable.preimage_comp (L := baseL) f ih
  | project _ ih => exact Set.Definable.exists_of_finite (L := baseL) ih

/-- Schulz, Theorem 5.4, specialized to the canonical single-relation expansion:
preservation of unary definability implies preservation for all sublinear definable sets. -/
def H1 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (n : ℕ) (R : Set (Fin n → ℕ)), UnaryPreserved k n R →
    ∀ (m : ℕ) (S : Set (Fin m → ℕ)), DefExp k n R S → HasSublinearGrowth S → DefBase k S

/-- Under preservation of unary definability, the additional relation admits a construction
from base and sublinear predicates using the indicated first-order operations. -/
def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (n : ℕ) (R : Set (Fin n → ℕ)), UnaryPreserved k n R → Generated k n R R

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_26409.main := by
  intro h₁ h₂ k hk n R hUnary
  exact generated_definable k n R (h₁ k hk n R hUnary) (h₂ k hk n R hUnary)

end OMA.R_arxiv_2610_26409_R1
