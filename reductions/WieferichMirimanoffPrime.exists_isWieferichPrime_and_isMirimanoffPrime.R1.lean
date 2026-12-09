import FormalConjectures.Wikipedia.WieferichMirimanoffPrime

open WieferichMirimanoffPrime

-- Reduction WieferichMirimanoffPrime.exists_isWieferichPrime_and_isMirimanoffPrime.R1
-- Credit: @DiscoCharlie

namespace OMA.R_WieferichMirimanoffPrime_exists_isWieferichPrime_and_isMirimanoffPrime_R1

/--
Structural equivalence for a simultaneous Wieferich and Mirimanoff prime: any such prime satisfies
$p \ge 13$, is a Wieferich prime to every $3$-smooth base $2^a 3^b$, and satisfies the
half-exponent splitting $2^{(p-1)/2} \equiv \pm 1 \pmod{p^2}$ and
$3^{(p-1)/2} \equiv \pm 1 \pmod{p^2}$.
-/
def H1 : Prop :=
  (∃ p : ℕ, IsWieferichPrime p ∧ IsMirimanoffPrime p) ↔
  (∃ p : ℕ, p.Prime ∧ 13 ≤ p ∧
    (∀ a b : ℕ, IsWieferichPrimeBase (2 ^ a * 3 ^ b) p) ∧
    (p ^ 2 ∣ 2 ^ ((p - 1) / 2) - 1 ∨ p ^ 2 ∣ 2 ^ ((p - 1) / 2) + 1) ∧
    (p ^ 2 ∣ 3 ^ ((p - 1) / 2) - 1 ∨ p ^ 2 ∣ 3 ^ ((p - 1) / 2) + 1))

/--
Remaining open conjecture: there exists a prime $p \ge 13$ that is a Wieferich prime to every
$3$-smooth base $2^a 3^b$ and satisfies the half-exponent $\pm 1 \pmod{p^2}$ splitting for bases
$2$ and $3$.
-/
def H2 : Prop :=
  ∃ p : ℕ, p.Prime ∧ 13 ≤ p ∧
    (∀ a b : ℕ, IsWieferichPrimeBase (2 ^ a * 3 ^ b) p) ∧
    (p ^ 2 ∣ 2 ^ ((p - 1) / 2) - 1 ∨ p ^ 2 ∣ 2 ^ ((p - 1) / 2) + 1) ∧
    (p ^ 2 ∣ 3 ^ ((p - 1) / 2) - 1 ∨ p ^ 2 ∣ 3 ^ ((p - 1) / 2) + 1)

theorem main : H1 → H2 → type_of% @WieferichMirimanoffPrime.exists_isWieferichPrime_and_isMirimanoffPrime :=
  fun h1 h2 => h1.mpr h2

end OMA.R_WieferichMirimanoffPrime_exists_isWieferichPrime_and_isMirimanoffPrime_R1
