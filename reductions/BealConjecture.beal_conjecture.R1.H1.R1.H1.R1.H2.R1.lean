import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Second Case of FLT (R1.H1.R1.H1.R1.H2): Semistable Frey-Hellegouarch Curve and Ramified v_p(Q) = 1 Cyclotomic Descent

Reduction BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H2.R1 of step
BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H2.

Establishes pairwise coprimality, the exact minimal globally semistable Frey-Hellegouarch elliptic
curve `E : WeierstrassCurve ℤ` (`256 * E.Δ = (a * b * c) ^ (2 * p)`, globally semistable at every
prime including `2`, `2 * p ∣ v_l(E.Δ)` at every odd prime, `2 <= v_2(E.Δ)`), and full ramified
`v_p(Q) = 1` cyclotomic descent with `2 * p | l - 1` on every cofactor prime divisor for
Second-Case FLT solutions (`p | a * b * c`, `p >= 5` prime), splitting cleanly into `p | c` (`H2`)
vs `p | a` (`H3`, unifying `p | a` and `p | b` by `a <-> b` symmetry).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H2_R1

/-- Unconditional pairwise coprimality, globally semistable Frey-Hellegouarch elliptic curve, and
ramified v_p(Q) = 1 cyclotomic descent for Second-Case FLT solutions (p | a * b * c, p >= 5). -/
def H1 : Prop :=
  ∀ p a b c : ℕ, p.Prime → 5 ≤ p → 0 < a → 0 < b → 0 < c → a.Coprime b →
    p ∣ a * b * c → a ^ p + b ^ p = c ^ p →
    (a.Coprime c ∧ b.Coprime c ∧ a < c ∧ b < c) ∧
    (∃ E : WeierstrassCurve ℤ, 0 < E.Δ ∧ 256 * E.Δ = ((a : ℤ) * b * c) ^ (2 * p) ∧
      (∀ l : ℕ, l.Prime → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 2 < l → 2 * p ∣ E.Δ.natAbs.factorization l) ∧
      2 ≤ E.Δ.natAbs.factorization 2) ∧
    ((p ∣ c ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (a + b) * p = s ^ p ∧ (a ^ p + b ^ p) / (a + b) = p * t ^ p) ∨
     (p ∣ a ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (c - b) * p = s ^ p ∧ (c ^ p - b ^ p) / (c - b) = p * t ^ p) ∨
     (p ∣ b ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (c - a) * p = s ^ p ∧ (c ^ p - a ^ p) / (c - a) = p * t ^ p))

/-- Second Case of FLT with p | c, armed with the globally semistable Frey-Hellegouarch elliptic
curve and full ramified v_p(Q) = 1 cyclotomic descent. -/
def H2 : Prop :=
  ∀ p a b c s t : ℕ, p.Prime → 5 ≤ p → 0 < a → 0 < b → 0 < c →
    a.Coprime b → a.Coprime c → b.Coprime c → a < c → b < c → p ∣ c →
    (∃ E : WeierstrassCurve ℤ, 0 < E.Δ ∧ 256 * E.Δ = ((a : ℤ) * b * c) ^ (2 * p) ∧
      (∀ l : ℕ, l.Prime → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 2 < l → 2 * p ∣ E.Δ.natAbs.factorization l) ∧
      2 ≤ E.Δ.natAbs.factorization 2) →
    0 < s → 1 < t → s.Coprime t → p ∣ s → ¬ p ∣ t →
    (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) →
    (a + b) * p = s ^ p → (a ^ p + b ^ p) / (a + b) = p * t ^ p →
    a ^ p + b ^ p ≠ c ^ p

/-- Second Case of FLT with p | a (unifying p | a and p | b by symmetry), armed with the globally
semistable Frey-Hellegouarch elliptic curve and full ramified v_p(Q) = 1 cyclotomic descent. -/
def H3 : Prop :=
  ∀ p a b c s t : ℕ, p.Prime → 5 ≤ p → 0 < a → 0 < b → 0 < c →
    a.Coprime b → a.Coprime c → b.Coprime c → a < c → b < c → p ∣ a →
    (∃ E : WeierstrassCurve ℤ, 0 < E.Δ ∧ 256 * E.Δ = ((a : ℤ) * b * c) ^ (2 * p) ∧
      (∀ l : ℕ, l.Prime → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 2 < l → 2 * p ∣ E.Δ.natAbs.factorization l) ∧
      2 ≤ E.Δ.natAbs.factorization 2) →
    0 < s → 1 < t → s.Coprime t → p ∣ s → ¬ p ∣ t →
    (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) →
    (c - b) * p = s ^ p → (c ^ p - b ^ p) / (c - b) = p * t ^ p →
    a ^ p + b ^ p ≠ c ^ p

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 p a b c hp hp5 ha hb hc hab hpdiv heq
  obtain ⟨⟨hac, hbc, hlt_a, hlt_b⟩, hE, hram⟩ := h1 p a b c hp hp5 ha hb hc hab hpdiv heq
  rcases hram with ⟨hpc, s, t, hs, ht, hst, hps, hpt, hl2p, h1', h2'⟩ |
    ⟨hpa, s, t, hs, ht, hst, hps, hpt, hl2p, h1', h2'⟩ |
    ⟨hpb, s, t, hs, ht, hst, hps, hpt, hl2p, h1', h2'⟩
  · exact h2 p a b c s t hp hp5 ha hb hc hab hac hbc hlt_a hlt_b hpc hE hs ht hst hps hpt hl2p h1' h2' heq
  · exact h3 p a b c s t hp hp5 ha hb hc hab hac hbc hlt_a hlt_b hpa hE hs ht hst hps hpt hl2p h1' h2' heq
  · have hE_swap : ∃ E : WeierstrassCurve ℤ, 0 < E.Δ ∧ 256 * E.Δ = ((b : ℤ) * a * c) ^ (2 * p) ∧
        (∀ l : ℕ, l.Prime → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
        (∀ l : ℕ, l.Prime → 2 < l → 2 * p ∣ E.Δ.natAbs.factorization l) ∧
        2 ≤ E.Δ.natAbs.factorization 2 := by
      obtain ⟨E, hpos, hΔ, hss, hrib, h2⟩ := hE
      exact ⟨E, hpos, by rw [hΔ]; ring, hss, hrib, h2⟩
    exact h3 p b a c s t hp hp5 hb ha hc hab.symm hbc hac hlt_b hlt_a hpb hE_swap hs ht hst hps hpt hl2p h1' h2'
      (by rw [add_comm]; exact heq)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H2_R1
