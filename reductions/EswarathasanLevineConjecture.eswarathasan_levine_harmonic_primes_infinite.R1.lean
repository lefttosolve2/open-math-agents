import FormalConjectures.Wikipedia.EswarathasanLevineConjecture
import Mathlib

/-!
Eswarathasan and Levine's digit recurrence (Discrete Math. 91 (1991), Theorem 3.1)
reduces harmonic-prime testing to four rows of `p` residues. Write `a = p-1`.
The only allowed base-`p` digit strings are the root, `a`, `a0`, and `aa`.
A child has the form `p*u+r`. The test only needs `H_r` for `r<p` and one
constant `H_u/p` per row. Boyd studied harmonic primes with this tree in
Experimental Mathematics 3 (1994), §4. The infinitude of primes passing
the finite test is open.
-/

namespace OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1

open EswarathasanLevineConjecture

private lemma parent_mem {p n : ℕ} (hp : 5 ≤ p)
    (hn : n ∈ ({0, p - 1, p * (p - 1), p * (p - 1) + (p - 1)} : Finset ℕ)) :
    n / p ∈ ({0, p - 1, p * (p - 1), p * (p - 1) + (p - 1)} : Finset ℕ) := by
  have ha : p - 1 < p := by omega
  have hpos : 0 < p := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn ⊢
  rcases hn with rfl | rfl | rfl | rfl
  · simp
  · exact Or.inl (Nat.div_eq_of_lt ha)
  · simp [hpos]
  · simp [Nat.mul_add_div hpos, Nat.div_eq_of_lt ha]

/-- The classical digit recurrence, including the necessary parent condition. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ u : ℕ, ∀ r : Fin p,
    (p : ℤ) ∣ (harmonic (p * u + r)).num ↔
      (p : ℤ) ∣ (harmonic u).num ∧ (p : ℤ) ∣ (harmonic u / p + harmonic r).num

/-- Arbitrarily large primes pass the four finite rows of residue tests. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ p : ℕ, b < p ∧ p.Prime ∧ 5 ≤ p ∧
    let a := p - 1
    let nodes : Finset ℕ := {0, a, p * a, p * a + a}
    ∀ u ∈ nodes, ∀ r : Fin p,
      (p : ℤ) ∣ (harmonic u / p + harmonic r).num ↔ p * u + r ∈ nodes

theorem main : H1 → H2 →
    type_of% @EswarathasanLevineConjecture.eswarathasan_levine_harmonic_primes_infinite := by
  intro digit tested
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨p, hbp, hp, hp5, test⟩ := tested b
  let a := p - 1
  let nodes : Finset ℕ := {0, a, p * a, p * a + a}
  change ∀ u ∈ nodes, ∀ r : Fin p,
    (p : ℤ) ∣ (harmonic u / p + harmonic r).num ↔ p * u + r ∈ nodes at test
  have classify (n : ℕ) : (p : ℤ) ∣ (harmonic n).num ↔ n ∈ nodes := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · simp [hn, nodes]
      let r : Fin p := ⟨n % p, Nat.mod_lt n hp.pos⟩
      have split : p * (n / p) + (r : ℕ) = n := Nat.div_add_mod n p
      have parent := ih (n / p) (Nat.div_lt_self (by omega) hp.one_lt)
      have step := digit p hp hp5 (n / p) r
      rw [split, parent] at step
      constructor
      · intro h
        obtain ⟨hm, hr⟩ := step.mp h
        exact split ▸ (test _ hm r).mp hr
      · intro h
        have hm := parent_mem hp5 h
        exact step.mpr ⟨hm, (test _ hm r).mpr (split.symm ▸ h)⟩
  have hpos : 0 < a := by dsimp [a]; omega
  have hlt : a < p * a := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
  have eqnodes : harmonicNumDivisibleSet p = ({a, p * a, p * a + a} : Set ℕ) := by
    ext n
    change (1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num) ↔ _
    rw [classify]
    simp only [nodes, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  refine ⟨p, ⟨hp, hp5, ?_⟩, hbp⟩
  rw [eqnodes, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton] <;>
    simp <;> omega

end OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1
