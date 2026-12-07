import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R4 of step CollatzConjecture.collatz_conjecture.R1.H2
-- Credit: @para1lel

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R4

open CollatzConjecture

/-- A nontrivial periodic orbit has an odd member `u > 1` whose successor is the largest member. -/
def H1 : Prop := ∀ n k : ℕ, 0 < n → 0 < k → collatzStep^[k] n = n →
  (n = 1 ∨ n = 2 ∨ n = 4) ∨ ∃ (S : ℕ → Prop) (u : ℕ),
    1 < u ∧ Odd u ∧ S u ∧ S (3*u+1) ∧ (∀ x, S x → 0<x ∧ x≤3*u+1) ∧
    (∀ x, S x → ∃ y, S y ∧ collatzStep y=x) ∧ (∀ x, S x → S (collatzStep x)) ∧
    ∃ j, 0<j ∧ collatzStep^[j] u=u

/-- Bounded forward and backward orbit segments constrain the peak modulo coprime moduli. -/
def H2 : Prop := ∀ (S : ℕ → Prop) (u : ℕ), 1<u → Odd u → S u →
  (∀ x, S x → 0<x ∧ x≤3*u+1) → (∀ x, S x → ∃ y, S y ∧ collatzStep y=x) →
  (∀ x, S x → S (collatzStep x)) →
  (u%81=20 ∨ u%81=26 ∨ u%81=44 ∨ u%81=71 ∨ u%81=74 ∨ u%81=80) ∧
  u%128 ∈ ({1,5,13,17,21,29,33,37,45,49,53,61,65,69,77,81,85,93,101,109,113,117} : Finset ℕ)

/-- Rule out periodicity at the surviving maximum odd members. -/
def H3 : Prop := ∀ u j : ℕ, 1<u → 0<j →
  (u%81=20 ∨ u%81=26 ∨ u%81=44 ∨ u%81=71 ∨ u%81=74 ∨ u%81=80) →
  u%128 ∈ ({1,5,13,17,21,29,33,37,45,49,53,61,65,69,77,81,85,93,101,109,113,117} : Finset ℕ) →
  (∀ i : ℕ, collatzStep^[i] u ≤ 3*u+1) → collatzStep^[j] u ≠ u

theorem main : H1 → H2 → H3 → OMA.R_CollatzConjecture_collatz_conjecture_R1.H2 := by
  intro peak sieve residual n k hn hk hr
  rcases peak n k hn hk hr with h | ⟨S,u,hu,ho,hs,_,bound,pre,step,j,hj,hret⟩
  · exact h
  obtain ⟨hm,ht⟩ := sieve S u hu ho hs bound pre step
  apply False.elim (residual u j hu hj hm ht ?_ hret)
  intro i
  apply (bound _ ?_).2
  induction i with
  | zero => exact hs
  | succ i ih => simpa only [Function.iterate_succ_apply'] using step _ ih

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R4
