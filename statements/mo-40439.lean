import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-!
# Exact sampling and prime valuations of random smooth integers

Source: Charles, MathOverflow 40439, https://mathoverflow.net/questions/40439
Credit: @MacChan1203

Use the uniform law requested in the author's comment. Smoothness allows
prime divisors at most S. We give an exact prime-by-prime sampler and the
joint distribution asked for in the alternative formulation. No asymptotic
approximation or running-time bound is assumed.

The table splits at the least remaining prime p. Skip p, or take a factor
p and recurse on the scaled interval. Its first component counts the
possibilities and its second decodes a zero-based rank. The depth budget
allows one step per skipped prime and at most b successful divisions.
-/

namespace OMA.S_mo_40439

def primes (S : ℕ) : Finset ℕ :=
  (Finset.range (S + 1)).filter Nat.Prime

/-- Positive integers in (l,h] with prime factors confined to P. -/
def box (P : Finset ℕ) (l h : ℕ) : Finset ℕ :=
  (Finset.Ioc l h).filter (fun n => n.primeFactors ⊆ P)

def table : ℕ → Finset ℕ → ℕ → ℕ → ℕ × (ℕ → ℕ)
  | 0, _, _, _ => (0, fun _ => 0)
  | r + 1, P, l, h =>
    if h = 0 then (0, fun _ => 0)
    else if hp : P.Nonempty then
      let p := P.min' hp
      let a := table r (P.erase p) l h
      let c := table r P (l / p) (h / p)
      (a.1 + c.1, fun i => if i < a.1 then a.2 i else p * c.2 (i - a.1))
    else (if l = 0 then 1 else 0, fun _ => 1)

/-- A uniformly chosen rank gives one uniform b-bit S-smooth integer.
For any selected primes T, encode the requested exponents by a positive
integer d supported on T. The final count divided by the total is their
joint probability. A singleton with d = p^e gives the law of v_p.
For a prime window one may take all primes between m and m^k, then
aggregate the atoms by the number of distinct factors or by multiplicity. -/
theorem main : ∀ b S : ℕ, 0 < b → 2 ≤ S →
    let P := primes S
    let l := 2 ^ (b - 1) - 1
    let h := 2 ^ b - 1
    let r := P.card + b + 1
    let t := table r P l h
    0 < t.1 ∧ t.1 = (box P l h).card ∧
      (Finset.range t.1).image t.2 = box P l h ∧
      Set.InjOn t.2 (↑(Finset.range t.1) : Set ℕ) ∧
      ∀ T : Finset ℕ, T ⊆ P → ∀ d : ℕ, 0 < d → d.primeFactors ⊆ T →
        ((box P l h).filter (fun n => ∀ p ∈ T, n.factorization p = d.factorization p)).card =
          (table r (P \ T) (l / d) (h / d)).1 := by
  sorry

end OMA.S_mo_40439
