import OMAStatements.S_oeis_a286178
import Mathlib

/-!
Disproof of the conjecture in OEIS A286178 at n = 8, p = 31.

31 is a prime with 5 < 31 < 2*(8+1)^2 = 162, but 31 does not divide a(8).
To compute, each summand binomial(2k,k)/4^k is replaced by the product
t(k) = Prod_{j<k} (2j+1)/(2j+2), using (k+1)*C(2k+2,k+1) = 2*(2k+1)*C(2k,k); the
resulting rational arithmetic is evaluated by the kernel.
-/

namespace OMA.A286178Disproof

open OMA.S_oeis_a286178

def t : ℕ → ℚ
  | 0 => 1
  | k + 1 => t k * (2 * k + 1) / (2 * k + 2)

theorem ht (k : ℕ) : ((Nat.choose (2 * k) k : ℚ) / 4 ^ k) = t k := by
  induction k with
  | zero => simp [t]
  | succ k ih =>
    rw [t, ← ih]
    have h := Nat.succ_mul_centralBinom_succ k
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    have h' : ((k + 1 : ℕ) : ℚ) * ((2 * (k + 1)).choose (k + 1) : ℕ) =
        2 * (2 * k + 1) * ((2 * k).choose k : ℕ) := by exact_mod_cast h
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp
    push_cast at h' ⊢
    linear_combination 2 * h'

def F (n : ℕ) : ℚ := (∑ k ∈ Finset.range (n ^ 2), t k) / n

theorem hF (n : ℕ) :
    ((∑ k ∈ Finset.range (n ^ 2), ((Nat.choose (2 * k) k : ℚ) / 4 ^ k)) / n) = F n := by
  simp only [ht, F]

def b (n : ℕ) : ℕ :=
  (∑ i ∈ Finset.Icc 1 n,
    (((F i).num * (F (i + 1)).den : ℚ) / ((F (i + 1)).num * (F i).den))).den

theorem hab (n : ℕ) : a n = b n := by
  simp only [a, b, A285388, A285389, hF]

theorem c8 : ¬ 31 ∣ a 8 := by
  rw [hab]
  decide +kernel

end OMA.A286178Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286178.main) := by
  intro h
  exact OMA.A286178Disproof.c8 (h 8 (by norm_num) 31 (by norm_num) (by norm_num) (by norm_num))
