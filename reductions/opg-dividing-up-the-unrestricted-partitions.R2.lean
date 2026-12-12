import OMAStatements.S_opg_dividing_up_the_unrestricted_partitions
import Mathlib

/-!
# Prime powers as independent blocks for Newman's signing problem

Credit: @tyagishubham177
Source: https://www.openproblemgarden.org/op/dividing_up_the_unrestricted_partitions

In degree n, the logarithmic derivative sees only the rows indexed
by divisors of n. For each prime, take its first power q above
sqrt N. Up to degree N, no equation can meet two such blocks.
The coefficient at zero is treated as one, regardless of the
unused index zero in a sign row.
-/

namespace OMA.R_opg_dividing_up_the_unrestricted_partitions_R2

open Finset OMA.S_opg_dividing_up_the_unrestricted_partitions

/-- Divisor-local constraints over disjoint sets of multiples can
be solved separately, retaining the shared assignment elsewhere. -/
def H1 : Prop :=
  ∀ (N : ℕ) (Q : ℕ → Prop) (C : ℕ → (ℕ → ℕ → ℤ) → Prop),
    (∀ a, Q a → N < a*a) →
    (∀ a b, Q a → Q b → a ≠ b → a.Coprime b) →
    (∀ n, 0 < n → n ≤ N → ∀ x y : ℕ → ℕ → ℤ, (∀ k, k ∣ n → x k = y k) → C n x → C n y) →
    ∀ x : ℕ → ℕ → ℤ, (∀ k m, x k m = 1 ∨ x k m = -1) →
    (∀ n, 0 < n → n ≤ N → (∀ q, Q q → ¬ q ∣ n) → C n x) →
    (∀ q, Q q → q ≤ N → ∃ y : ℕ → ℕ → ℤ, (∀ k m, y k m = 1 ∨ y k m = -1) ∧
      (∀ k, ¬ q ∣ k → y k = x k) ∧ (∀ n, 0 < n → n ≤ N → q ∣ n → C n y)) →
    ∃ z : ℕ → ℕ → ℤ, (∀ k m, z k m = 1 ∨ z k m = -1) ∧ ∀ n, 0 < n → n ≤ N → C n z

/-- The integer coefficients of z times the logarithmic derivative
convert products to sums and determine a series with constant one. -/
def H2 : Prop :=
  ∃ b : (ℕ → ℤ) → ℕ → ℤ,
    (∀ f : ℕ → ℤ, ∀ n : ℕ, 0 < n →
      b f n = (n : ℤ) * f n - ∑ i ∈ Ico 1 n, b f i * f (n-i)) ∧
    ∀ (N : ℕ) (f : ℕ → ℤ) (x : ℕ → ℕ → ℤ), f 0 = 1 →
    (∀ n, 0 < n → n ≤ N →
      b f n = ∑ k ∈ n.divisors, (k : ℤ) * b (x k) (n/k)) →
    ∀ n ≤ N, signedCoeff x n = f n

/-- Finite compatibility problem. Choose a flat output and shared
rows. For each q there is a separate test of length N / q.
The witnesses to different tests need not agree inside the blocks. -/
def H3 : Prop :=
  ∀ b : (ℕ → ℤ) → ℕ → ℤ,
    (∀ f : ℕ → ℤ, ∀ n : ℕ, 0 < n →
      b f n = (n : ℤ) * f n - ∑ i ∈ Ico 1 n, b f i * f (n-i)) →
    ∀ N : ℕ,
    let Q := fun q : ℕ => N < q*q ∧
      ∃ p a : ℕ, p.Prime ∧ q = p^a ∧ ∀ i < a, p^i * p^i ≤ N
    ∃ (f : ℕ → ℤ) (x : ℕ → ℕ → ℤ),
      f 0 = 1 ∧ (∀ n ≤ N, |f n| ≤ 1) ∧ (∀ k m, x k m = 1 ∨ x k m = -1) ∧
      (∀ n, 0 < n → n ≤ N → (∀ q, Q q → ¬ q ∣ n) →
        b f n = ∑ k ∈ n.divisors, (k : ℤ) * b (x k) (n/k)) ∧
      ∀ q, Q q → q ≤ N → ∃ y : ℕ → ℕ → ℤ, (∀ k m, y k m = 1 ∨ y k m = -1) ∧
        (∀ k, ¬ q ∣ k → y k = x k) ∧ (∀ n, 0 < n → n ≤ N → q ∣ n →
          b f n = ∑ k ∈ n.divisors, (k : ℤ) * b (y k) (n/k))

/-- Compactness for the finite partition constraints. -/
def H4 : Prop :=
  (∀ N : ℕ, ∃ x : ℕ → ℕ → ℤ, (∀ k m, x k m = 1 ∨ x k m = -1) ∧
    ∀ n ≤ N, |signedCoeff x n| ≤ 1) →
  ∃ x : ℕ → ℕ → ℤ, (∀ k m, x k m = 1 ∨ x k m = -1) ∧
    ∀ n, |signedCoeff x n| ≤ 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_opg_dividing_up_the_unrestricted_partitions.main := by
  intro glue bridge finiteTest compact
  obtain ⟨b, hb, recover⟩ := bridge
  apply compact
  intro N
  let Q := fun q : ℕ => N < q*q ∧
      ∃ p a : ℕ, p.Prime ∧ q = p^a ∧ ∀ i < a, p^i * p^i ≤ N
  have cop : ∀ u v, Q u → Q v → u ≠ v → u.Coprime v := by
    rintro u v ⟨hu, p, a, hp, rfl, ha⟩ ⟨hv, q, d, hq, rfl, hd⟩ ne
    apply Nat.coprime_pow_primes a d hp hq
    intro eq
    subst q
    rcases lt_trichotomy a d with h | h | h
    · exact not_lt_of_ge (hd a h) hu
    · exact ne (by rw [h])
    · exact not_lt_of_ge (ha d h) hv
  obtain ⟨f, x, f0, small, signs, shared, blocks⟩ := finiteTest b hb N
  let C := fun (n : ℕ) (x : ℕ → ℕ → ℤ) =>
      b f n = ∑ k ∈ n.divisors, (k : ℤ) * b (x k) (n/k)
  have loc : ∀ n, 0 < n → n ≤ N → ∀ x y : ℕ → ℕ → ℤ, (∀ k, k ∣ n → x k = y k) → C n x → C n y := by
    intro n _ _ x y same hx
    unfold C at hx ⊢
    rw [hx]
    apply sum_congr rfl
    intro k hk
    rw [same k (Nat.mem_divisors.mp hk).1]
  obtain ⟨z, sz, hz⟩ := glue N Q C (fun _ h => h.1) cop loc x signs shared blocks
  refine ⟨z, sz, ?_⟩
  intro n hn
  rw [recover N f z f0 hz n hn]
  exact small n hn

end OMA.R_opg_dividing_up_the_unrestricted_partitions_R2
