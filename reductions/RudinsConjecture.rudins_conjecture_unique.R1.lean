import FormalConjectures.Wikipedia.RudinsConjecture

-- Reduction RudinsConjecture.rudins_conjecture_unique.R1
-- Credit: @DiscoCharlie

/-!
# Extremal-Attainment and Quadratic-Residue Reduction of Rudin's Uniqueness Conjecture

Eliminates `Qmax N` (`sSup`) and establishes the baseline lower bound $4 \le Q(N; 24, 1) \le Q(N; q, a)$
together with existence of a coprime quadratic residue $r^2 \equiv a \pmod{q}$.
-/

namespace OMA.R_RudinsConjecture_rudins_conjecture_unique_R1

open RudinsConjecture

/--
For every $N \ge 6$ and every non-trivial progression $(q, a)$ attaining $Q(N; q, a) = Q_{\max}(N)$,
we have $4 \le Q(N; 24, 1) \le Q(N; q, a)$, $Q(N; q', a') \le Q(N; q, a)$ for all non-trivial
$(q', a')$, and $a$ is a coprime quadratic residue modulo $q$.
-/
def H1 : Prop :=
  ∀ N : ℕ, 6 ≤ N → ∀ q a : ℕ, IsNontrivial q a → Q N q a = Qmax N →
    4 ≤ Q N 24 1 ∧ Q N 24 1 ≤ Q N q a ∧
    (∀ q' a' : ℕ, IsNontrivial q' a' → Q N q' a' ≤ Q N q a) ∧
    (∃ r : ℕ, Nat.Coprime r q ∧ r ^ 2 ≡ a [MOD q])

/--
Remaining open uniqueness core without `Qmax`: any non-trivial progression $(q, a)$ maximizing
$Q(N; \cdot, \cdot)$ for $N \ge 6$ (hence satisfying $4 \le Q(N; 24, 1) \le Q(N; q, a)$ and
having $a$ a coprime square mod $q$) must have $q = 24$.
-/
def H2 : Prop :=
  ∀ N : ℕ, 6 ≤ N → ∀ q a : ℕ, IsNontrivial q a →
    4 ≤ Q N 24 1 → Q N 24 1 ≤ Q N q a →
    (∀ q' a' : ℕ, IsNontrivial q' a' → Q N q' a' ≤ Q N q a) →
    (∃ r : ℕ, Nat.Coprime r q ∧ r ^ 2 ≡ a [MOD q]) →
    q = 24

theorem main : H1 → H2 → type_of% @RudinsConjecture.rudins_conjecture_unique := by
  intro h1 h2 N hN q a hqa hmax
  obtain ⟨h4, h24, hall, hqr⟩ := h1 N hN q a hqa hmax
  exact h2 N hN q a hqa h4 h24 hall hqr

end OMA.R_RudinsConjecture_rudins_conjecture_unique_R1
