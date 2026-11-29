import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1
import Mathlib

/-!
First part: every odd prime `p ∣ n` contributes `v₂(1 + p ^ e) ≥ 1` to the balance sum, and at
least `2` when `p ≡ 3 (mod 4)` and `e` is odd (then `p ^ e ≡ 3 (mod 4)`). Second part: if
`d = 0` then `v₂(v) = 0` and an odd prime is at least `3`; otherwise `2 ^ v₂(d) ∣ d`, so
`z ≥ 2 d + 1 ≥ 2 ^ (v₂(v) + 1) + 1`.
-/

namespace MDStep71246H1

theorem two_pow_le (m k : ℕ) (hm : m ≠ 0) (h : 2 ^ k ∣ m) : k ≤ m.factorization 2 :=
  (Nat.prime_two.pow_dvd_iff_le_factorization hm).1 h

theorem term_bound (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    1 + (if p % 4 = 3 ∧ Odd e then 1 else 0) ≤ (1 + p ^ e).factorization 2 := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hpe : Odd (p ^ e) := hodd.pow
  have hne : 1 + p ^ e ≠ 0 := by omega
  split_ifs with hc
  · obtain ⟨h3, k, rfl⟩ := hc
    have hmod : p ^ (2 * k + 1) % 4 = 3 := by
      rw [Nat.pow_mod, h3, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    exact two_pow_le _ 2 hne (by norm_num; omega)
  · obtain ⟨j, hj⟩ := hpe
    exact two_pow_le _ 1 hne ⟨j + 1, by omega⟩

end MDStep71246H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1.H1 := by
  intro n hn hbal
  refine ⟨?_, ?_⟩
  · rw [hbal, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.1 hp
    exact MDStep71246H1.term_bound p _ (Nat.prime_of_mem_primeFactors hpf) hp2
  · intro z d hz hz2 hzd hdv
    by_cases hd : d = 0
    · subst hd
      rw [Nat.factorization_zero, Finsupp.zero_apply] at hdv
      rw [← hdv]
      have := hz.two_le
      have : z ≠ 2 := hz2
      have hz3 : 3 ≤ z := by omega
      simpa using hz3
    · have hpow : 2 ^ d.factorization 2 ∣ d := Nat.ordProj_dvd d 2
      have hle : 2 ^ d.factorization 2 ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hpow
      rw [← hdv, pow_succ]
      omega
