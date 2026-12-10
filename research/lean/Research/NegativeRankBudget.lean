import Mathlib

namespace NegativeRankBudget

/-- An unreserved element spends the full unit of excess. All multiplicities
are therefore one, and every other element belongs to the reserve. -/
theorem exhausted {A R : Finset ℕ} {f : ℕ → ℕ} {r : ℕ}
    (positive : ∀ q ∈ A, 0 < f q)
    (budget : (∑ q ∈ A, (f q - if q ∈ R then 1 else 0)) ≤ 1)
    (unreserved : r ∈ A \ R) :
    ∀ q ∈ A, f q = 1 ∧ (q = r ∨ q ∈ R) := by
  classical
  let d (q : ℕ) := f q - if q ∈ R then 1 else 0
  obtain ⟨hr, hn⟩ := Finset.mem_sdiff.mp unreserved
  have at_r : d r = f r := by simp [d, hn]
  have split := Finset.sum_erase_add A d hr
  change (∑ q ∈ A, d q) ≤ 1 at budget
  have pr := positive r hr
  rw [at_r] at split
  intro q hq
  by_cases eq : q = r
  · subst q
    exact ⟨by omega, Or.inl rfl⟩
  · have le := Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨eq,hq⟩ : q ∈ A.erase r)
    have zero : d q = 0 := by omega
    have pq := positive q hq
    by_cases hR : q ∈ R
    · simp [d,hR] at zero
      exact ⟨by omega, Or.inr hR⟩
    · simp [d,hR] at zero
      omega

/-- Strict descent inside the reserve makes the least element the unique
unreserved element of any nonempty support. -/
theorem exhausted_of_descent {A R : Finset ℕ} {f : ℕ → ℕ}
    (nonempty : A.Nonempty)
    (positive : ∀ q ∈ A, 0 < f q)
    (budget : (∑ q ∈ A, (f q - if q ∈ R then 1 else 0)) ≤ 1)
    (descent : ∀ q ∈ A, q ∈ R → ∃ p ∈ A, p < q) :
    let r := A.min' nonempty
    A \ R = {r} ∧ ∀ q ∈ A, f q = 1 := by
  classical
  let r := A.min' nonempty
  have hr : r ∈ A := Finset.min'_mem A nonempty
  have nr : r ∉ R := by
    intro m
    obtain ⟨p,pm,low⟩ := descent r hr m
    exact (Nat.not_lt_of_le (Finset.min'_le A p pm)) low
  have prop := exhausted positive budget (Finset.mem_sdiff.mpr ⟨hr,nr⟩)
  refine ⟨Finset.ext (fun q => ?_),fun q h => (prop q h).1⟩
  simp only [Finset.mem_sdiff,Finset.mem_singleton]
  constructor
  · rintro ⟨hq,nR⟩
    exact ((prop q hq).2.resolve_right nR)
  · rintro rfl
    exact ⟨hr,nr⟩

/-- The statement for the supported prime-power part, including empty support. -/
theorem supported_part_squarefree {A R : Finset ℕ} {f : ℕ → ℕ}
    (primes : ∀ q ∈ A, q.Prime) (positive : ∀ q ∈ A, 0 < f q)
    (budget : (∑ q ∈ A, (f q - if q ∈ R then 1 else 0)) ≤ 1)
    (descent : ∀ q ∈ A, q ∈ R → ∃ p ∈ A, p < q) :
    Squarefree (∏ q ∈ A, q^(f q)) := by
  classical
  have one (q : ℕ) (hq : q∈A) := (exhausted_of_descent ⟨q,hq⟩ positive budget descent).2 q hq
  have eq : (∏ q ∈ A, q^(f q)) = ∏ q ∈ A, q := Finset.prod_congr rfl (by
    intro q hq
    rw [one q hq,pow_one])
  rw [eq]
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
    (fun p hp => (primes p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primes p hp) (primes q hq)).mpr ne)

end NegativeRankBudget

#print axioms NegativeRankBudget.exhausted
#print axioms NegativeRankBudget.exhausted_of_descent
#print axioms NegativeRankBudget.supported_part_squarefree
