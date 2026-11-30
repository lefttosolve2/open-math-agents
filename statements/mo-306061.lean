import Mathlib

/-!
# Deciding cellularity of finite-field algebras

Johannes Hahn's answer to Mare, https://mathoverflow.net/questions/306061/306284

An exhaustive search decides cellularity over finite fields, including when the
involution is unspecified. Cell data are expressed as a finite strict order of
nonempty cells, a square-indexed basis in each cell, and a linear anti-involution.
A finite quiver algebra over a finite field is a particular case.
-/

namespace OMA.S_mo_306061

open scoped BigOperators

abbrev CellIndex {n : ℕ} (size : Fin n → ℕ) :=
  Σ l : Fin n, Fin (size l) × Fin (size l)

def ValidCellDatum (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    {n : ℕ} (size : Fin n → ℕ) (below : Fin n → Fin n → Bool)
    (basis : CellIndex size → A) (star : A → A) : Prop :=
  (∀ l, 0 < size l) ∧
  ((∀ l, below l l = false) ∧
    (∀ l m j, below l m = true → below m j = true → below l j = true)) ∧
  (∀ i j, basis i = basis j → i = j) ∧
  (∀ coeff : CellIndex size → K, (∑ i, coeff i • basis i) = 0 → ∀ i, coeff i = 0) ∧
  (∀ a : A, ∃ coeff : CellIndex size → K, (∑ i, coeff i • basis i) = a) ∧
  ((∀ a b, star (a + b) = star a + star b) ∧ (∀ (r : K) a, star (r • a) = r • star a) ∧
    (∀ a b, star (a * b) = star b * star a) ∧ star 1 = 1 ∧ (∀ a, star (star a) = a)) ∧
  (∀ l s t, star (basis ⟨l, s, t⟩) = basis ⟨l, t, s⟩) ∧
  ∀ (a : A) l s, ∃ coeff : Fin (size l) → K, ∀ t,
    ∃ lower : CellIndex size → K,
      (∀ i, below i.1 l = false → lower i = 0) ∧
      a * basis ⟨l, s, t⟩ =
        (∑ r, coeff r • basis ⟨l, r, t⟩) + ∑ i, lower i • basis i

def IsCellular (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K A] : Prop :=
  ∃ (n : ℕ) (size : Fin n → ℕ) (below : Fin n → Fin n → Bool)
    (basis : CellIndex size → A) (star : A → A), ValidCellDatum K size below basis star

abbrev Candidate (A : Type*) (bound : ℕ) :=
  Σ n : Fin (bound + 1), Σ size : Fin n.val → Fin (bound + 1),
    (Fin n.val → Fin n.val → Bool) × (CellIndex (fun l => (size l).val) → A) × (A → A)

def checkCellularity (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (A : Type*) [Ring A] [Algebra K A] [Fintype A] [DecidableEq A] : Bool :=
  letI (d : Candidate A (Fintype.card A)) :
      Decidable (ValidCellDatum K (fun l => (d.2.1 l).val) d.2.2.1 d.2.2.2.1 d.2.2.2.2) := by
    unfold ValidCellDatum
    repeat' refine @instDecidableAnd _ _ ?_ ?_
    all_goals infer_instance
  decide (∃ d : Candidate A (Fintype.card A),
    ValidCellDatum K (fun l => (d.2.1 l).val) d.2.2.1 d.2.2.2.1 d.2.2.2.2)

theorem main :
    ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K]
      (A : Type*) [Ring A] [Algebra K A] [Fintype A] [DecidableEq A],
      checkCellularity K A = true ↔ IsCellular K A := by
  sorry

end OMA.S_mo_306061
