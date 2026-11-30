import FormalConjectures.Wikipedia.KummerVandiver

-- Reduction KummerVandiver.kummer_vandiver.R1 of Kummer–Vandiver conjecture
-- Credit: @leonidasbuechler
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Kummer–Vandiver = `h⁺ ∣ h` (regular primes) + the verified range + irregular primes beyond it

Write `h = h(ℚ(ζ_p))` and `h⁺ = h(ℚ(ζ_p)⁺)` for the class numbers of the `p`-th cyclotomic field
and of its maximal real subfield. The conjecture says `p ∤ h⁺`. It is classically split as follows.

* `H1` (**classical, published**): `h⁺ ∣ h`. The extension `ℚ(ζ_p) / ℚ(ζ_p)⁺` is ramified (at the
  prime above `p`), so it contains no nontrivial unramified subextension and class field theory
  makes the norm map of class groups surjective (Washington, *Introduction to Cyclotomic Fields*,
  2nd ed., Theorem 4.10 and Theorem 4.14). Consequently the conjecture holds for every **regular**
  prime (`p ∤ h`): this is why Kummer–Vandiver is a statement about irregular primes only.
* `H2` (**published computation**): the conjecture holds for all primes `p < 2^31`
  (D. Hart, D. Harvey, W. Ong, *Irregular primes to two billion*, Math. Comp. 86 (2017),
  3031–3049; earlier ranges by Buhler–Crandall–Ernvall–Metsänkylä–Shokrollahi).
* `H3` (**the open core**): for irregular primes `p ≥ 2^31` (those with `p ∣ h`), `p ∤ h⁺`.

`main` combines them: below `2^31` use `H2`; above, a regular prime is handled by `H1`
(`p ∣ h⁺ ∣ h` would contradict `p ∤ h`), an irregular one by `H3`.
-/

namespace OMA.R_KummerVandiver_kummer_vandiver_R1

open NumberField CyclotomicField IsCyclotomicExtension

/-- Classical (Washington, Theorem 4.14): the class number of the maximal real subfield of
`ℚ(ζ_p)` divides the class number of `ℚ(ζ_p)`. -/
def H1 : Prop :=
  ∀ p : ℕ+, p.Prime →
    classNumber (maximalRealSubfield (CyclotomicField p ℚ)) ∣ classNumber (CyclotomicField p ℚ)

/-- Hart–Harvey–Ong (2017): `p` does not divide `h(ℚ(ζ_p)⁺)` for every prime `p < 2^31`. -/
def H2 : Prop :=
  ∀ p : ℕ+, p.Prime → (p : ℕ) < 2 ^ 31 →
    ¬ ↑p ∣ (classNumber (maximalRealSubfield (CyclotomicField p ℚ)))

/-- Open core: for every irregular prime `p ≥ 2^31` (`p ∣ h(ℚ(ζ_p))`), `p` does not divide
`h(ℚ(ζ_p)⁺)`. -/
def H3 : Prop :=
  ∀ p : ℕ+, p.Prime → 2 ^ 31 ≤ (p : ℕ) → ↑p ∣ classNumber (CyclotomicField p ℚ) →
    ¬ ↑p ∣ (classNumber (maximalRealSubfield (CyclotomicField p ℚ)))

theorem main : H1 → H2 → H3 → type_of% @KummerVandiver.kummer_vandiver := by
  intro h1 h2 h3 p hp
  rcases lt_or_ge (p : ℕ) (2 ^ 31) with hlt | hge
  · exact h2 p hp hlt
  · by_cases hirr : (p : ℕ) ∣ classNumber (CyclotomicField p ℚ)
    · exact h3 p hp hge hirr
    · intro hdvd
      exact hirr (hdvd.trans (h1 p hp))

end OMA.R_KummerVandiver_kummer_vandiver_R1
