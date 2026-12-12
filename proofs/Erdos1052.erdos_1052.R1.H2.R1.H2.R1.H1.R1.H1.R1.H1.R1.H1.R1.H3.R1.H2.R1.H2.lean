import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2:
-- the thick 607 family with a = 16 mod 32, 65537 a repeated prime with exponent 16 mod 32, 4365089 a
-- repeated prime with exponent 4 mod 8, and 87121 a repeated prime with exponent 64 mod 128.  The reduction
-- derived 6529 in S, 58689313 in S and |S| <= 7 for this class.  The class is empty: the product formula
-- forces three further repeated primes, so S has at least eight members.
--   13203457 divides 87121^64 + 1, and 17 divides 13203457 + 1;
--   38899171806337 divides 65537^16 + 1, and 23 divides 38899171806337 + 1;
--   731762088686190817 divides 65537^16 + 1, and 131 divides 731762088686190817 + 1.
-- A simple prime q of n passes every odd prime of 1 + q to n, and 17, 23, 131 are not among the primes of n
-- below 2100, so each of the three primes is repeated (lemma mem_forced_repeated of the reduction file).
-- Together with 65537, 4365089, 87121, 6529, 58689313 that is eight members of S, against |S| <= 7.

namespace S34E1052Card8

-- The modular power certificate and the Lucas certificates below are copied from the merged reduction file
-- Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R2 (namespaces Unitary607Modular and
-- Unitary607Primes), which is a sibling reduction and so cannot be imported here.

theorem lc {p : ℕ} (a : ZMod p) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime := by norm_num) (h : p - 1 = L.prod := by norm_num)
    (h1 : a ^ (p - 1) = 1 := by reduce_mod_char)
    (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1 := by simp; reduce_mod_char; decide) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

theorem c1 : Nat.Prime 33766642193 := lc 3 [2, 2, 2, 2, 317, 6657461]

theorem prime_38899171806337 : Nat.Prime 38899171806337 := lc 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 33766642193] (by simp [c1] <;> norm_num)

theorem c2 : Nat.Prime 29416339 := lc 3 [2, 3, 3, 3, 7, 59, 1319]

theorem prime_731762088686190817 : Nat.Prime 731762088686190817 := lc 5 [2, 2, 2, 2, 2, 3, 19, 19, 43, 16693, 29416339] (by simp [c2] <;> norm_num)

theorem zmod_of_dvd {p k q : ℕ} (h : q ∣ p ^ k + 1) : (p : ZMod q) ^ k + 1 = 0 := by
  have h0 := (ZMod.natCast_eq_zero_iff (p ^ k + 1) q).mpr h
  push_cast at h0
  exact h0

theorem prime_13203457 : Nat.Prime 13203457 := by norm_num

theorem dvd_13203457 : 13203457 ∣ 87121 ^ 64 + 1 := by decide +kernel

theorem dvd_38899171806337 : 38899171806337 ∣ 65537 ^ 16 + 1 := by decide +kernel

theorem dvd_731762088686190817 : 731762088686190817 ∣ 65537 ^ 16 + 1 := by decide +kernel

theorem card_eight : 8 ≤ ({65537, 4365089, 87121, 6529, 58689313, 13203457, 38899171806337,
    731762088686190817} : Finset ℕ).card := by decide +kernel

-- 13203457 divides 87121^64 + 1 and 17 divides 13203457 + 1.
theorem mem_13203457 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h87 : 87121 ∈ S) (he : n.factorization 87121 % 128 = 64) : 13203457 ∈ S :=
  Erdos1052V87121.mem_forced_repeated (k := 64) (r := 17) h hS hs h87 he
    prime_13203457 (by decide) (zmod_of_dvd dvd_13203457)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

-- 38899171806337 divides 65537^16 + 1 and 23 divides 38899171806337 + 1.
theorem mem_38899171806337 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h65 : 65537 ∈ S) (he : n.factorization 65537 % 32 = 16) : 38899171806337 ∈ S :=
  Erdos1052V87121.mem_forced_repeated (k := 16) (r := 23) h hS hs h65 he
    prime_38899171806337 (by decide) (zmod_of_dvd dvd_38899171806337)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

-- 731762088686190817 divides 65537^16 + 1 and 131 divides 731762088686190817 + 1.
theorem mem_731762088686190817 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h65 : 65537 ∈ S) (he : n.factorization 65537 % 32 = 16) : 731762088686190817 ∈ S :=
  Erdos1052V87121.mem_forced_repeated (k := 16) (r := 131) h hS hs h65 he
    prime_731762088686190817 (by decide) (zmod_of_dvd dvd_731762088686190817)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

end S34E1052Card8

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro j
  refine ⟨0, ?_⟩
  intro n h hn S hS hz hp ha4 h3 h5 h7 h19 hN ha16 ha64 h31 hall h223 h607
    ha80 hna3 hna7 hlower hcard ha32 h65 j₁ hEq hj₂ hJ h65e h43 hcase h43e h87 he
    he64 h6529 h586 hcard7 hb4 hb32 hb64 hb128
  exfalso
  have h65S : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num, by decide, h65⟩
  have hA : 13203457 ∈ S := S34E1052Card8.mem_13203457 h hS hall h87 he64
  have hB : 38899171806337 ∈ S := S34E1052Card8.mem_38899171806337 h hS hall h65S h65e
  have hC : 731762088686190817 ∈ S := S34E1052Card8.mem_731762088686190817 h hS hall h65S h65e
  have hsub : ({65537, 4365089, 87121, 6529, 58689313, 13203457, 38899171806337,
      731762088686190817} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h65S, h43, h87, h6529, h586, hA, hB, hC⟩
  have h8 : 8 ≤ S.card := S34E1052Card8.card_eight.trans (Finset.card_le_card hsub)
  exact absurd (h8.trans hcard7) (by decide)
