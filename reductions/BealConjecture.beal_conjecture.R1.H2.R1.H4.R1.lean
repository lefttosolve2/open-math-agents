import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1
import Mathlib.Tactic

/-!
# Beal's Conjecture (Signature `(p, q, 4)` under `R1.H2.R1`): Signature Split, Local Obstructions, and Cyclotomic Descent

Reduction of `BealConjecture.beal_conjecture.R1.H2.R1.H4` (`A ^ p + B ^ q = C ^ 4` for odd primes `p, q`).

Eliminates common prime factors directly inside `main`, reduces to coprime positive triples
`(A, B, C)`, and separates `A ^ p + B ^ q ≠ C ^ 4` into three equipped signature classes:
* `H1`: Unconditional proof of pairwise coprimality, `2 ≤ C`, mod-7/9/8/16 obstructions, and full
  unramified/ramified cyclotomic descent (`6 ∣ l - 1` for `(3, 3, 4)` and `2 * p ∣ l - 1` with
  `v_p(Q) = 1` for `(p, p, 4)` with `p ≥ 5`).
* `H2`: Signature `(3, 3, 4)` (`A ^ 3 + B ^ 3 ≠ C ^ 4`) equipped with mod-7/9/8/16 obstructions
  and cubic cyclotomic descent.
* `H3`: Darmon-Merel signature `(p, p, 4)` (`A ^ p + B ^ p ≠ C ^ 4`, `p ≥ 5` prime) equipped with
  mod-16 obstructions and full `p`-th cyclotomic descent.
* `H4`: Distinct odd-prime signature `(p, q, 4)` (`3 ≤ p < q`, `5 ≤ q`) equipped with 2-adic/mod-16
  obstructions (`Even A → B % 8 = 1`, `Even B → A % 16 = 1`, `Even C → 16 ∣ A ^ p + B ^ q`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1

/-- Unconditional local obstructions and equal-exponent cyclotomic descent for coprime positive
solutions to `A ^ p + B ^ q = C ^ 4` (`p, q` odd primes, `p ≤ q`). -/
def H1 : Prop :=
  ∀ p q A B C : ℕ, p.Prime → 2 < p → q.Prime → 2 < q → p ≤ q →
    0 < A → 0 < B → 0 < C → A.Coprime B → A ^ p + B ^ q = C ^ 4 →
    (A.Coprime C ∧ B.Coprime C ∧ 2 ≤ C) ∧
    (p = 3 → q = 3 →
      C % 7 ≠ 3 ∧ C % 7 ≠ 4 ∧ C % 9 ≠ 4 ∧ C % 9 ≠ 5 ∧
      (Even C → 16 ∣ A + B) ∧ (Even A → B % 8 = 1) ∧ (Even B → A % 8 = 1) ∧
      ((¬ 3 ∣ A + B ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ ¬ 3 ∣ a ∧ ¬ 3 ∣ b ∧
          b % 2 = 1 ∧ (∀ l : ℕ, l.Prime → l ∣ b → 6 ∣ l - 1) ∧
          A + B = a ^ 4 ∧ (A ^ 3 + B ^ 3) / (A + B) = b ^ 4) ∨
       (3 ∣ A + B ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 3 ∣ a ∧ ¬ 3 ∣ b ∧
          b % 2 = 1 ∧ (∀ l : ℕ, l.Prime → l ∣ b → 6 ∣ l - 1) ∧
          3 * (A + B) = a ^ 4 ∧ (A ^ 3 + B ^ 3) / (A + B) = 3 * b ^ 4))) ∧
    (5 ≤ p → q = p →
      (Even C → 16 ∣ A + B) ∧ (Even A → B % 16 = 1) ∧ (Even B → A % 16 = 1) ∧
      ((¬ p ∣ A + B ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
          b % 2 = 1 ∧ (∀ l : ℕ, l.Prime → l ∣ b → 2 * p ∣ l - 1) ∧
          A + B = a ^ 4 ∧ (A ^ p + B ^ p) / (A + B) = b ^ 4) ∨
       (p ∣ A + B ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ p ∣ a ∧ ¬ p ∣ b ∧
          b % 2 = 1 ∧ (∀ l : ℕ, l.Prime → l ∣ b → 2 * p ∣ l - 1) ∧
          (A + B) * p = a ^ 4 ∧ (A ^ p + B ^ p) / (A + B) = p * b ^ 4))) ∧
    (p < q → (Even A → B % 8 = 1) ∧ (Even B → A % 16 = 1) ∧ (Even C → 16 ∣ A ^ p + B ^ q))

/-- Signature `(3, 3, 4)` (`A ^ 3 + B ^ 3 ≠ C ^ 4`) equipped with mod-7/9/8/16 obstructions and
cubic cyclotomic descent. -/
def H2 : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A.Coprime B → A.Coprime C → B.Coprime C → 2 ≤ C →
    C % 7 ≠ 3 → C % 7 ≠ 4 → C % 9 ≠ 4 → C % 9 ≠ 5 →
    (Even C → 16 ∣ A + B) → (Even A → B % 8 = 1) → (Even B → A % 8 = 1) →
    ((¬ 3 ∣ A + B ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ ¬ 3 ∣ a ∧ ¬ 3 ∣ b ∧
        b % 2 = 1 ∧ (∀ l : ℕ, l.Prime → l ∣ b → 6 ∣ l - 1) ∧
        A + B = a ^ 4 ∧ (A ^ 3 + B ^ 3) / (A + B) = b ^ 4) ∨
     (3 ∣ A + B ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 3 ∣ a ∧ ¬ 3 ∣ b ∧
        b % 2 = 1 ∧ (∀ l : ℕ, l.Prime → l ∣ b → 6 ∣ l - 1) ∧
        3 * (A + B) = a ^ 4 ∧ (A ^ 3 + B ^ 3) / (A + B) = 3 * b ^ 4)) →
    A ^ 3 + B ^ 3 ≠ C ^ 4

/-- Darmon-Merel signature `(p, p, 4)` (`A ^ p + B ^ p ≠ C ^ 4`, `p ≥ 5` prime) equipped with
mod-16 obstructions and full `p`-th cyclotomic descent. -/
def H3 : Prop :=
  ∀ p A B C : ℕ, p.Prime → 5 ≤ p → 0 < A → 0 < B → 0 < C →
    A.Coprime B → A.Coprime C → B.Coprime C → 2 ≤ C →
    (Even C → 16 ∣ A + B) → (Even A → B % 16 = 1) → (Even B → A % 16 = 1) →
    ((¬ p ∣ A + B ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
        b % 2 = 1 ∧ (∀ l : ℕ, l.Prime → l ∣ b → 2 * p ∣ l - 1) ∧
        A + B = a ^ 4 ∧ (A ^ p + B ^ p) / (A + B) = b ^ 4) ∨
     (p ∣ A + B ∧ ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ p ∣ a ∧ ¬ p ∣ b ∧
        b % 2 = 1 ∧ (∀ l : ℕ, l.Prime → l ∣ b → 2 * p ∣ l - 1) ∧
        (A + B) * p = a ^ 4 ∧ (A ^ p + B ^ p) / (A + B) = p * b ^ 4)) →
    A ^ p + B ^ p ≠ C ^ 4

/-- Distinct odd-prime signature `(p, q, 4)` (`3 ≤ p < q`, `5 ≤ q`) equipped with 2-adic/mod-16
obstructions. -/
def H4 : Prop :=
  ∀ p q A B C : ℕ, p.Prime → 2 < p → q.Prime → 5 ≤ q → p < q →
    0 < A → 0 < B → 0 < C → A.Coprime B → A.Coprime C → B.Coprime C → 2 ≤ C →
    (Even A → B % 8 = 1) → (Even B → A % 16 = 1) → (Even C → 16 ∣ A ^ p + B ^ q) →
    A ^ p + B ^ q ≠ C ^ 4

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 A B C p q hA hB hC hp2 hp hq2 hq heq
  by_cases hcop : A.Coprime B
  · exfalso
    have hstep : ∀ {p' q' A' B' : ℕ}, p'.Prime → 2 < p' → q'.Prime → 2 < q' → p' ≤ q' →
        0 < A' → 0 < B' → A'.Coprime B' → A' ^ p' + B' ^ q' = C ^ 4 → False := by
      intro p' q' A' B' hp' hp2' hq' hq2' hpq hA' hB' hcop' heq'
      obtain ⟨⟨hAC, hBC, hC2⟩, h33, hpp, hdist⟩ :=
        h1 p' q' A' B' C hp' hp2' hq' hq2' hpq hA' hB' (Nat.pos_of_ne_zero hC) hcop' heq'
      by_cases heqpq : p' = q'
      · subst heqpq
        by_cases hp3 : p' = 3
        · subst hp3
          obtain ⟨h7a, h7b, h9a, h9b, h16, h8a, h8b, hdesc⟩ := h33 rfl rfl
          exact h2 A' B' C hA' hB' (Nat.pos_of_ne_zero hC) hcop' hAC hBC hC2
            h7a h7b h9a h9b h16 h8a h8b hdesc heq'
        · have hp5 : 5 ≤ p' := by
            have hne4 : p' ≠ 4 := fun h => by rw [h] at hp'; exact (by decide : ¬ Nat.Prime 4) hp'
            omega
          obtain ⟨h16, h16a, h16b, hdesc⟩ := hpp hp5 rfl
          exact h3 p' A' B' C hp' hp5 hA' hB' (Nat.pos_of_ne_zero hC) hcop' hAC hBC hC2
            h16 h16a h16b hdesc heq'
      · have hlt : p' < q' := lt_of_le_of_ne hpq heqpq
        have hq5 : 5 ≤ q' := by
          have hne4 : q' ≠ 4 := fun h => by rw [h] at hq'; exact (by decide : ¬ Nat.Prime 4) hq'
          omega
        obtain ⟨h8a, h16b, h16c⟩ := hdist hlt
        exact h4 p' q' A' B' C hp' hp2' hq' hq5 hlt hA' hB' (Nat.pos_of_ne_zero hC)
          hcop' hAC hBC hC2 h8a h16b h16c heq'
    rcases le_total p q with hpq | hqp
    · exact hstep hp hp2 hq hq2 hpq (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hB) hcop heq
    · exact hstep hq hq2 hp hp2 hqp (Nat.pos_of_ne_zero hB) (Nat.pos_of_ne_zero hA) hcop.symm
        (by rw [Nat.add_comm]; exact heq)
  · have hg : Nat.gcd A B ≠ 1 := hcop
    let r := (Nat.gcd A B).minFac
    have hr : r.Prime := Nat.minFac_prime hg
    have hrA : r ∣ A := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left A B)
    have hrB : r ∣ B := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right A B)
    have hrC : r ∣ C := hr.dvd_of_dvd_pow (n := 4)
      (by rw [← heq]; exact dvd_add (dvd_pow hrA hp.ne_zero) (dvd_pow hrB hq.ne_zero))
    exact ⟨r, hr, hrA, hrB, hrC⟩

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1
