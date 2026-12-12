import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H2_R1_H2_R1

-- Binary exponentiation lets the kernel verify each Lucas witness directly.
theorem lc {p : ℕ} (a : ZMod p) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime := by norm_num) (h : p - 1 = L.prod := by norm_num)
    (h1 : a ^ (p - 1) = 1 := by reduce_mod_char)
    (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1 := by simp; reduce_mod_char; decide) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

private theorem c1 : Nat.Prime 212292779 := lc 2 [2, 947, 112087]
private theorem c2 : Nat.Prime 137130883 := lc 2 [2, 3, 7, 3265021]
private theorem c3 : Nat.Prime 3291141193 := lc 5 [2, 2, 2, 3, 137130883] (by simp [c2] <;> norm_num)
private theorem c4 : Nat.Prime 13164564773 := lc 2 [2, 2, 3291141193] (by simp [c3] <;> norm_num)
private theorem c5 : Nat.Prime 77764617112817456421627629713 := lc 5 [2, 2, 2, 2, 3, 11, 139, 379133, 212292779, 13164564773] (by simp [c4, c1] <;> norm_num)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

-- The certified prime Q divides 2^556 + 1. Its shift Q + 1 forces 80651,
-- and 80651 + 1 forces 13. Both Q + 1 and 13 + 1 supply 7, forcing 49 ∣ n.
private theorem exclude_residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 1112 = 556) : False := by
  have hn0 := hn.2.ne'
  have h3sq := ((honly 3).mpr rfl).2.2
  have h3mem := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, dvd_trans (by decide : 3 ∣ 3 ^ 2) h3sq, hn0⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun hle =>
      hr3 ((honly r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
    omega
  obtain ⟨hP, hbalance⟩ := kernel_balance_one hn h3mem (by decide) simple
  obtain ⟨child, root, uniqueSource, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := n.factorization 3) Nat.prime_three) hbalance
  rw [← Nat.factorization_def n Nat.prime_two] at hmod
  have hroot := (show 77764617112817456421627629713 ∣ 2 ^ 556 + 1 by
    rw [show (556 : ℕ) = 200 * 2 + 156 by decide, pow_add, pow_mul]
    decide +kernel).trans
    (two_pow_add_one_dvd_of_odd_mul (d := 556) hmod)
  have hq := root 77764617112817456421627629713 c5 (by decide) (by decide) hroot
  have hx := child 80651 (by norm_num) (by decide) (by decide) _ hq (by decide)
  have hy := child 13 (by norm_num) (by decide) (by decide) _ hx (by decide)
  have heq := uniqueSource 7 (by norm_num) (by decide) (by decide) _ hq _ hy (by decide) (by decide)
  exact (by decide : 77764617112817456421627629713 ≠ 13) heq

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hsolo _ _ _ _ hmod
  exact (exclude_residue hn hsolo hmod).elim
