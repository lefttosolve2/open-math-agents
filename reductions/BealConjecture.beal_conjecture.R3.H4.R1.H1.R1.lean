import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Beal's Conjecture (Ramified Branch FLT `p ≥ 5`): General Sophie Germain / Legendre Criterion and Barlow-Abel Descent

Reduction of `BealConjecture.beal_conjecture.R3.H4.R1.H1` (`∀ p : ℕ, p.Prime → 5 ≤ p → FermatLastTheoremFor p`).

Reduces `FermatLastTheoremFor p` to coprime positive triples `(a, b, c)` split into the First Case
(`¬ p ∣ a * b * c`, `H2`) and the Second Case (`p ∣ a * b * c`, `H3`), and proves unconditionally
in `H1`:
* Full pairwise coprimality `a.Coprime c ∧ b.Coprime c` and `a < c ∧ b < c`.
* In the First Case (`¬ p ∣ a * b * c`):
  - The general Sophie Germain / Legendre / Wendt auxiliary-prime obstruction: NO prime `q` can
    satisfy `(∀ x y z : ZMod q, x ^ p + y ^ p = z ^ p → x = 0 ∨ y = 0 ∨ z = 0)` and
    `(∀ z : ZMod q, z ^ p ≠ (p : ZMod q))`.
  - Explicit elimination of all Sophie Germain primes `(2 * p + 1).Prime` and Legendre primes
    `(4 * p + 1).Prime`.
  - Full Barlow-Abel factorization `a + b = s ^ p`, `c - b = u ^ p`, `c - a = v ^ p`,
    `c = s * α`, `a = u * β`, `b = v * γ` with `1 < α, β, γ` and `2 * p ∣ l - 1` for every prime
    `l ∣ α * β * γ`.
* In the Second Case (`p ∣ a * b * c`):
  - Full ramified `p`-th cyclotomic descent (`v_p(Q) = 1`, `1 < t`, `¬ p ∣ t`, `2 * p ∣ l - 1` for
    every prime `l ∣ t`) on the unique term divisible by `p`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H1_R1

/-- Unconditional structural theorem for coprime positive solutions to `a ^ p + b ^ p = c ^ p`
(`p ≥ 5` prime): pairwise coprimality, general Sophie Germain / Legendre obstruction + `2p+1`/`4p+1`
elimination + Barlow-Abel factorization in the First Case, and ramified `v_p(Q) = 1` cyclotomic
descent in the Second Case. -/
def H1 : Prop :=
  ∀ p a b c : ℕ, p.Prime → 5 ≤ p → 0 < a → 0 < b → 0 < c → a.Coprime b →
    a ^ p + b ^ p = c ^ p →
    (a.Coprime c ∧ b.Coprime c ∧ a < c ∧ b < c) ∧
    (¬ p ∣ a * b * c →
      ¬ (2 * p + 1).Prime ∧ ¬ (4 * p + 1).Prime ∧
      (∀ q : ℕ, q.Prime →
        (∀ x y z : ZMod q, x ^ p + y ^ p = z ^ p → x = 0 ∨ y = 0 ∨ z = 0) →
        (∀ z : ZMod q, z ^ p ≠ (p : ZMod q)) → False) ∧
      ∃ s u v α β γ : ℕ, 0 < s ∧ 0 < u ∧ 0 < v ∧ 1 < α ∧ 1 < β ∧ 1 < γ ∧
        a + b = s ^ p ∧ c - b = u ^ p ∧ c - a = v ^ p ∧
        c = s * α ∧ a = u * β ∧ b = v * γ ∧
        (∀ l : ℕ, l.Prime → l ∣ α * β * γ → 2 * p ∣ l - 1)) ∧
    (p ∣ a * b * c →
      (p ∣ c ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (a + b) * p = s ^ p ∧ (a ^ p + b ^ p) / (a + b) = p * t ^ p) ∨
      (p ∣ a ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (c - b) * p = s ^ p ∧ (c ^ p - b ^ p) / (c - b) = p * t ^ p) ∨
      (p ∣ b ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (c - a) * p = s ^ p ∧ (c ^ p - a ^ p) / (c - a) = p * t ^ p))

/-- First Case of FLT for `p ≥ 5` prime (`¬ p ∣ a * b * c`), restricted to primes admitting no
Sophie Germain / Legendre / Wendt auxiliary prime `q` and equipped with Barlow-Abel relations. -/
def H2 : Prop :=
  ∀ p a b c : ℕ, p.Prime → 5 ≤ p → 0 < a → 0 < b → 0 < c → a.Coprime b →
    a.Coprime c → b.Coprime c → a < c → b < c → ¬ p ∣ a * b * c →
    ¬ (2 * p + 1).Prime → ¬ (4 * p + 1).Prime →
    (∀ q : ℕ, q.Prime →
      (∀ x y z : ZMod q, x ^ p + y ^ p = z ^ p → x = 0 ∨ y = 0 ∨ z = 0) →
      (∀ z : ZMod q, z ^ p ≠ (p : ZMod q)) → False) →
    (∃ s u v α β γ : ℕ, 0 < s ∧ 0 < u ∧ 0 < v ∧ 1 < α ∧ 1 < β ∧ 1 < γ ∧
      a + b = s ^ p ∧ c - b = u ^ p ∧ c - a = v ^ p ∧
      c = s * α ∧ a = u * β ∧ b = v * γ ∧
      (∀ l : ℕ, l.Prime → l ∣ α * β * γ → 2 * p ∣ l - 1)) →
    a ^ p + b ^ p ≠ c ^ p

/-- Second Case of FLT for `p ≥ 5` prime (`p ∣ a * b * c`), equipped with ramified `v_p(Q) = 1`
cyclotomic descent and `2 * p ∣ l - 1` on prime divisors of the cofactor. -/
def H3 : Prop :=
  ∀ p a b c : ℕ, p.Prime → 5 ≤ p → 0 < a → 0 < b → 0 < c → a.Coprime b →
    a.Coprime c → b.Coprime c → a < c → b < c → p ∣ a * b * c →
    ((p ∣ c ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (a + b) * p = s ^ p ∧ (a ^ p + b ^ p) / (a + b) = p * t ^ p) ∨
     (p ∣ a ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (c - b) * p = s ^ p ∧ (c ^ p - b ^ p) / (c - b) = p * t ^ p) ∨
     (p ∣ b ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (c - a) * p = s ^ p ∧ (c ^ p - a ^ p) / (c - a) = p * t ^ p)) →
    a ^ p + b ^ p ≠ c ^ p

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H4_R1.H1 := by
  intro h1 h2 h3 p hp hp5 a b c ha hb hc heq
  let d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
  have hda : d ∣ a := Nat.gcd_dvd_left a b
  have hdb : d ∣ b := Nat.gcd_dvd_right a b
  have hdc : d ∣ c := by
    have hdp : d ^ p ∣ c ^ p := by
      rw [← heq]
      exact dvd_add (pow_dvd_pow_of_dvd hda p) (pow_dvd_pow_of_dvd hdb p)
    exact (Nat.pow_dvd_pow_iff hp.ne_zero).mp hdp
  obtain ⟨a', ha'⟩ := hda
  obtain ⟨b', hb'⟩ := hdb
  obtain ⟨c', hc'⟩ := hdc
  have ha'_pos : 0 < a' := by
    by_contra h; push Not at h; have : a' = 0 := by omega
    rw [this, mul_zero] at ha'; exact ha ha'
  have hb'_pos : 0 < b' := by
    by_contra h; push Not at h; have : b' = 0 := by omega
    rw [this, mul_zero] at hb'; exact hb hb'
  have hc'_pos : 0 < c' := by
    by_contra h; push Not at h; have : c' = 0 := by omega
    rw [this, mul_zero] at hc'; exact hc hc'
  have hcop' : a'.Coprime b' := by
    have hg : Nat.gcd (d * a') (d * b') = d := by rw [← ha', ← hb']
    rw [Nat.gcd_mul_left] at hg
    exact Nat.eq_of_mul_eq_mul_left hd_pos (by simpa using hg)
  have heq' : a' ^ p + b' ^ p = c' ^ p := by
    have hdp_pos : 0 < d ^ p := by positivity
    apply Nat.eq_of_mul_eq_mul_left hdp_pos
    calc d ^ p * (a' ^ p + b' ^ p) = (d * a') ^ p + (d * b') ^ p := by rw [mul_add, mul_pow, mul_pow]
      _ = a ^ p + b ^ p := by rw [← ha', ← hb']
      _ = c ^ p := heq
      _ = (d * c') ^ p := by rw [hc']
      _ = d ^ p * c' ^ p := by rw [mul_pow]
  obtain ⟨⟨hac, hbc, hlt_a, hlt_b⟩, hfc, hsc⟩ :=
    h1 p a' b' c' hp hp5 ha'_pos hb'_pos hc'_pos hcop' heq'
  by_cases hp_div : p ∣ a' * b' * c'
  · exact h3 p a' b' c' hp hp5 ha'_pos hb'_pos hc'_pos hcop' hac hbc hlt_a hlt_b hp_div
      (hsc hp_div) heq'
  · obtain ⟨h2p, h4p, hgen, hba⟩ := hfc hp_div
    exact h2 p a' b' c' hp hp5 ha'_pos hb'_pos hc'_pos hcop' hac hbc hlt_a hlt_b hp_div
      h2p h4p hgen hba heq'

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H1_R1
