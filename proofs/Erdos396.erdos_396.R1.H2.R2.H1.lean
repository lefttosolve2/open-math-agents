import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2
import Mathlib

/-!
# Kummer carry lower bound for `Erdos396.erdos_396.R1.H2.R2.H1`

By Kummer's theorem (`Nat.factorization_choose'`), the `p`-adic valuation of
`Nat.centralBinom n = (2 * n).choose n` equals the number of base-`p` carries when `n` is
added to itself over `1 ≤ j ≤ Nat.log p (2 * n)`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2.H1 := by
  intro p n hp
  have hchoose := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hchoose]
  have hset : (Finset.Icc 1 (Nat.log p (n + n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) =
      (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, two_mul]
    omega
  rw [hset]
