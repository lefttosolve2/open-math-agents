import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Diagonal unramified cyclotomic FLT (R3.H3.R1.H1.R1.H2): General Sophie Germain / Legendre Criterion and Descent

Reduction BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H2.R1 of step
BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H2.

For any coprime positive solution (a ^ k + b ^ k) / (a + b) = t ^ k with a + b = s ^ k,
not k | a + b, k prime >= 5 (k != 7), multiplying gives a ^ k + b ^ k = (s * t) ^ k with
not k | s * t:
- H1 proves unconditionally pairwise coprimality (a.Coprime c, b.Coprime c, c = s * t),
  not k | c, the general Sophie Germain / Legendre / Wendt auxiliary-prime theorem +
  full Barlow-Abel factorization in the First Case (not k | a * b), and ramified
  v_k(Q) = 1 cyclotomic descent in the Second Case (k | a or k | b).
- H2 isolates the First Case (not k | a * b) carrying the general auxiliary-prime exclusion
  and full Barlow-Abel witnesses.
- H3 isolates the Second Case (unified to k | a by a <-> b symmetry) carrying full ramified
  v_k(Q) = 1 cyclotomic descent.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1

/-- Unconditional structural theorem for diagonal unramified cyclotomic FLT solutions:
c := s * t satisfies not k | c, general Sophie Germain / Legendre / Wendt obstruction +
Barlow-Abel in the First Case, and ramified v_k(Q) = 1 descent in the Second Case. -/
def H1 : Prop :=
  ∀ a b k s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → 5 ≤ k →
    ¬ k ∣ a + b → a + b = s ^ k → 2 ≤ t → (a ^ k + b ^ k) / (a + b) = t ^ k →
    let c := s * t
    0 < c ∧ a ^ k + b ^ k = c ^ k ∧ a.Coprime c ∧ b.Coprime c ∧ a < c ∧ b < c ∧ ¬ k ∣ c ∧
    (¬ k ∣ a * b →
      (∀ q : ℕ, q.Prime →
        (∀ x y z : ZMod q, x ^ k + y ^ k = z ^ k → x = 0 ∨ y = 0 ∨ z = 0) →
        (∀ z : ZMod q, z ^ k ≠ (k : ZMod q)) → False) ∧
      ∃ s' u v α β γ : ℕ, 0 < s' ∧ 0 < u ∧ 0 < v ∧ 1 < α ∧ 1 < β ∧ 1 < γ ∧
        a + b = s' ^ k ∧ c - b = u ^ k ∧ c - a = v ^ k ∧
        c = s' * α ∧ a = u * β ∧ b = v * γ ∧
        (∀ l : ℕ, l.Prime → l ∣ α * β * γ → 2 * k ∣ l - 1)) ∧
    (k ∣ a * b →
      (k ∣ a ∧ ∃ u v : ℕ, 0 < u ∧ 1 < v ∧ u.Coprime v ∧ k ∣ u ∧ ¬ k ∣ v ∧
        (∀ l : ℕ, l.Prime → l ∣ v → 2 * k ∣ l - 1) ∧
        (c - b) * k = u ^ k ∧ (c ^ k - b ^ k) / (c - b) = k * v ^ k) ∨
      (k ∣ b ∧ ∃ u v : ℕ, 0 < u ∧ 1 < v ∧ u.Coprime v ∧ k ∣ u ∧ ¬ k ∣ v ∧
        (∀ l : ℕ, l.Prime → l ∣ v → 2 * k ∣ l - 1) ∧
        (c - a) * k = u ^ k ∧ (c ^ k - a ^ k) / (c - a) = k * v ^ k))

/-- First Case of FLT for primes k >= 5 (k != 7) with general auxiliary-prime exclusion
and full Barlow-Abel factorization. -/
def H2 : Prop :=
  ∀ a b c k : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c →
    a < c → b < c → k.Prime → 5 ≤ k → k ≠ 7 → ¬ k ∣ a * b → ¬ k ∣ c →
    (∀ q : ℕ, q.Prime →
      (∀ x y z : ZMod q, x ^ k + y ^ k = z ^ k → x = 0 ∨ y = 0 ∨ z = 0) →
      (∀ z : ZMod q, z ^ k ≠ (k : ZMod q)) → False) →
    (∃ s' u v α β γ : ℕ, 0 < s' ∧ 0 < u ∧ 0 < v ∧ 1 < α ∧ 1 < β ∧ 1 < γ ∧
      a + b = s' ^ k ∧ c - b = u ^ k ∧ c - a = v ^ k ∧
      c = s' * α ∧ a = u * β ∧ b = v * γ ∧
      (∀ l : ℕ, l.Prime → l ∣ α * β * γ → 2 * k ∣ l - 1)) →
    a ^ k + b ^ k ≠ c ^ k

/-- Second Case of FLT for primes k >= 5 (k != 7) unified to k | a (by symmetry), carrying
ramified v_k(Q) = 1 cyclotomic descent. -/
def H3 : Prop :=
  ∀ a b c k u v : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c →
    a < c → b < c → k.Prime → 5 ≤ k → k ≠ 7 → k ∣ a → ¬ k ∣ c →
    0 < u → 1 < v → u.Coprime v → k ∣ u → ¬ k ∣ v →
    (∀ l : ℕ, l.Prime → l ∣ v → 2 * k ∣ l - 1) →
    (c - b) * k = u ^ k → (c ^ k - b ^ k) / (c - b) = k * v ^ k →
    a ^ k + b ^ k ≠ c ^ k

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 a b k r s t ha hb hab hk hko hk7 hk3 hr hkn hs hrk ht2 heq
  rcases hrk.symm with rfl
  have hk5 : 5 ≤ k := by obtain ⟨m, hm⟩ := hko; have := hk.two_le; omega
  obtain ⟨hcpos, hsum, hac, hbc, hlt_a, hlt_b, hnkc, hfc, hsc⟩ :=
    h1 a b k s t ha hb hab hk hk5 hkn hs ht2 heq
  by_cases hkab : k ∣ a * b
  · rcases hsc hkab with ⟨hka, u, v, hu, hv, huv, hku, hkv, hl2k, h1', h2'⟩ |
      ⟨hkb, u, v, hu, hv, huv, hku, hkv, hl2k, h1', h2'⟩
    · exact h3 a b (s * t) k u v ha hb hcpos hab hac hbc hlt_a hlt_b hk hk5 hk7 hka hnkc
        hu hv huv hku hkv hl2k h1' h2' hsum
    · exact h3 b a (s * t) k u v hb ha hcpos hab.symm hbc hac hlt_b hlt_a hk hk5 hk7 hkb hnkc
        hu hv huv hku hkv hl2k h1' h2' (by rw [add_comm]; exact hsum)
  · obtain ⟨hgen, hba⟩ := hfc hkab
    exact h2 a b (s * t) k ha hb hcpos hab hac hbc hlt_a hlt_b hk hk5 hk7 hkab hnkc hgen hba hsum

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1
