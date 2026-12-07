import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1
import Mathlib.Data.Nat.Factors

-- Credit: @Cylonyx

/-!
# Odd prime support in the coprime-exponent case

With an even base first and both bases greater than one, each summand
has an odd prime divisor because neither base is a power of two.
The two odd primes differ from each other and from the output prime.
The even base contributes the prime two as well.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1

private theorem odd_prime_dvd {n : ℕ} (hn : 1 < n)
    (hpow : ¬ ∃ j : ℕ, 0 < j ∧ n = 2 ^ j) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ Odd q := by
  rcases n.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨j, hj⟩ | h
  · have hj0 : 0 < j := by
      by_contra! h
      have hz : j = 0 := by omega
      simp [hz] at hj
      omega
    exact False.elim (hpow ⟨j, hj0, hj⟩)
  · exact h

private theorem no_output_prime_dvd {a b x y p k : ℕ} (hp : p.Prime)
    (hx : x ≠ 0) (hk : k ≠ 0) (hab : a.Coprime b)
    (heq : a ^ x + b ^ y = p ^ k) : ¬ p ∣ a := by
  intro hpa
  have hsum : p ∣ a ^ x + b ^ y := by
    rw [heq]
    exact dvd_pow (dvd_refl p) hk
  have hpb := hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow hpa hx)).mp hsum)
  exact (hp.coprime_iff_not_dvd.mp (hab.coprime_dvd_left hpa)) hpb

/-- The unit odd summand. -/
def H1 : Prop :=
  ∀ {a x p k : ℕ}, 0 < a → Even a → 2 < x → 2 < k →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → 2 < p → p.Prime →
    a ^ x + 1 ≠ p ^ k

/-- The nonunit case, with two distinct odd primes other than the output prime. -/
def H2 : Prop :=
  ∀ {a b x y p k : ℕ}, 1 < a → 1 < b → 2 < x → 2 < y → 2 < k →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    2 < p → p.Prime → Nat.Coprime x y →
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ Odd q ∧ Odd r ∧ q ∣ a ∧ r ∣ b ∧
      q ≠ r ∧ q ≠ p ∧ r ≠ p) → a ^ x + b ^ y ≠ p ^ k

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro hunit hnonunit a b x y p k ha hb hx hy hk hab hae hbo ha2 hb2 hp2 hp hxy heq
  by_cases hb1 : b = 1
  · subst b
    exact hunit ha hae hx hk ha2 hp2 hp (by simpa only [one_pow] using heq)
  have ha1 : 1 < a := by
    have heven := Nat.even_iff.mp hae
    omega
  have hb_gt : 1 < b := by omega
  obtain ⟨q, hq, hqa, hqo⟩ := odd_prime_dvd ha1 ha2
  obtain ⟨r, hr, hrb, hro⟩ := odd_prime_dvd hb_gt hb2
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hpa := no_output_prime_dvd hp hx0 hk0 hab heq
  have heq_swap : b ^ y + a ^ x = p ^ k := (Nat.add_comm _ _).trans heq
  have hpb := no_output_prime_dvd hp hy0 hk0 hab.symm heq_swap
  have hqr : q ≠ r := by
    rintro rfl
    exact (hq.coprime_iff_not_dvd.mp (hab.coprime_dvd_left hqa)) hrb
  have hqp : q ≠ p := fun h => hpa (h ▸ hqa)
  have hrp : r ≠ p := fun h => hpb (h ▸ hrb)
  exact hnonunit ha1 hb_gt hx hy hk hab hae hbo ha2 hb2 hp2 hp hxy
    ⟨q, r, hq, hr, hqo, hro, hqa, hrb, hqr, hqp, hrp⟩ heq

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1
