import OMAReductions.R_OeisA212334_conjecture_2_R1
import Mathlib

-- Proof of OeisA212334.conjecture_2.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `OeisA212334.conjecture_2.R1.H1`

1. Splits `a n = 1 + ∑ k ∈ Finset.Ico 1 n, ...` for all $n \ge 1$.
2. Proves termwise monotonicity of the summand in $n$, showing `S (p ^ (r - 1)) ≤ S (p ^ r)`.
3. Proves $p \equiv 1, 5 \pmod 6$ for primes $p \ge 5$ and bridges `%` equality to exact
   divisibility via `Nat.modEq_iff_dvd'`.
-/

namespace OMA.P_OeisA212334_conjecture_2_R1_H1

open OeisA212334

private lemma a_eq_one_add_ico {n : ℕ} (hn : 1 ≤ n) :
    a n = 1 + ∑ k ∈ Finset.Ico 1 n, n.choose k * (n - 1).choose k * (n + k - 1).choose k ^ 2 := by
  have hne : n ≠ 0 := by omega
  unfold a
  rw [if_neg hne]
  have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

private lemma ico_sum_mono {m n : ℕ} (hmn : m ≤ n) :
    (∑ k ∈ Finset.Ico 1 m, m.choose k * (m - 1).choose k * (m + k - 1).choose k ^ 2) ≤
    (∑ k ∈ Finset.Ico 1 n, n.choose k * (n - 1).choose k * (n + k - 1).choose k ^ 2) := by
  have hsub : Finset.Ico 1 m ⊆ Finset.Ico 1 n := Finset.Ico_subset_Ico_right hmn
  calc ∑ k ∈ Finset.Ico 1 m, m.choose k * (m - 1).choose k * (m + k - 1).choose k ^ 2
      ≤ ∑ k ∈ Finset.Ico 1 m, n.choose k * (n - 1).choose k * (n + k - 1).choose k ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : m.choose k ≤ n.choose k := Nat.choose_le_choose k hmn
        have h2 : (m - 1).choose k ≤ (n - 1).choose k := Nat.choose_le_choose k (by omega)
        have h3 : (m + k - 1).choose k ≤ (n + k - 1).choose k := Nat.choose_le_choose k (by omega)
        exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.pow_le_pow_left h3 2)
    _ ≤ ∑ k ∈ Finset.Ico 1 n, n.choose k * (n - 1).choose k * (n + k - 1).choose k ^ 2 :=
        Finset.sum_le_sum_of_subset hsub

private lemma prime_mod_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h1 | h1 <;> omega
  have h3 : ¬ 3 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h1 | h1 <;> omega
  omega

theorem proof : OMA.R_OeisA212334_conjecture_2_R1.H1 := by
  have bridge : ∀ {p r : ℕ}, p.Prime → 5 ≤ p → 2 ≤ r →
      (a (p ^ r) % (p ^ (3 * r + 3)) = a (p ^ (r - 1)) % (p ^ (3 * r + 3)) ↔
       p ^ (3 * r + 3) ∣
         (∑ k ∈ Finset.Ico 1 (p ^ r),
           (p ^ r).choose k * (p ^ r - 1).choose k * (p ^ r + k - 1).choose k ^ 2) -
         (∑ k ∈ Finset.Ico 1 (p ^ (r - 1)),
           (p ^ (r - 1)).choose k * (p ^ (r - 1) - 1).choose k * (p ^ (r - 1) + k - 1).choose k ^ 2)) := by
    intro p r hp hp5 hr2
    have hpow1 : 1 ≤ p ^ (r - 1) := Nat.one_le_pow _ _ hp.pos
    have hpow2 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
    have hle_pow : p ^ (r - 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
    rw [a_eq_one_add_ico hpow2, a_eq_one_add_ico hpow1]
    set S1 := ∑ k ∈ Finset.Ico 1 (p ^ (r - 1)),
      (p ^ (r - 1)).choose k * (p ^ (r - 1) - 1).choose k * (p ^ (r - 1) + k - 1).choose k ^ 2
    set S2 := ∑ k ∈ Finset.Ico 1 (p ^ r),
      (p ^ r).choose k * (p ^ r - 1).choose k * (p ^ r + k - 1).choose k ^ 2
    have hS : S1 ≤ S2 := ico_sum_mono hle_pow
    change (1 + S2) ≡ (1 + S1) [MOD p ^ (3 * r + 3)] ↔ p ^ (3 * r + 3) ∣ S2 - S1
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (by omega : 1 + S1 ≤ 1 + S2)]
    have hsub : 1 + S2 - (1 + S1) = S2 - S1 := by omega
    rw [hsub]
  constructor
  · intro h p r hp hp5 _ hr2
    exact (bridge hp hp5 hr2).mp (h p r hp hp5 hr2)
  · intro h p r hp hp5 hr2
    exact (bridge hp hp5 hr2).mpr (h p r hp hp5 (prime_mod_six hp hp5) hr2)

end OMA.P_OeisA212334_conjecture_2_R1_H1

theorem OMA.solution : OMA.R_OeisA212334_conjecture_2_R1.H1 :=
  OMA.P_OeisA212334_conjecture_2_R1_H1.proof
