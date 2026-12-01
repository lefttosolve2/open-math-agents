import OMAReductions.R_oeis_a387731_R1

-- Credit: @eltociear
-- Invariant on the history: its two latest terms p, q are coprime and both ≥ 2. Then k = q·r, with r a prime larger than the sum of the history, is admissible (k > p, k not yet used, gcd(k,p) = 1, gcd(k,q) = q > 1), so the fallback sInf is taken over a nonempty set and every chosen term is admissible, hence positive; the invariant is preserved because the new term k is coprime to p and gcd(k,q) > 1 forces k ≥ 2.

namespace EltQ_oeis_a387731_R1

open OMA.S_oeis_a387731

open Classical in
theorem next_ok (p q : ℕ) (rest : List ℕ) (hcop : Nat.Coprime p q) (hq : 2 ≤ q) (hp : 2 ≤ p) :
    ok (p :: q :: rest) p q (next (p :: q :: rest)) := by
  have hne : ∃ k, p < k ∧ ok (p :: q :: rest) p q k := by
    obtain ⟨r, hrN, hr⟩ := Nat.exists_infinite_primes ((p :: q :: rest).sum + p + 1)
    have hpr : p + 1 ≤ r := by omega
    have hrq : r ≤ q * r := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨q * r, by omega, Nat.mul_pos (by omega) hr.pos, ?_, ?_, ?_⟩
    · intro hmem
      have := List.le_sum_of_mem hmem
      omega
    · apply Nat.Coprime.mul_left
      · exact hcop.symm
      · exact (Nat.Prime.coprime_iff_not_dvd hr).mpr fun h => by
          have := Nat.le_of_dvd (by omega) h; omega
    · rw [Nat.gcd_mul_right_left]; omega
  simp only [next]
  split_ifs with h
  · have := Finset.max'_mem _ h
    exact (Finset.mem_filter.mp this).2
  · exact (Nat.sInf_mem hne).2

theorem hist_inv : ∀ m : ℕ, ∃ p q rest, hist m = p :: q :: rest ∧ Nat.Coprime p q ∧ 2 ≤ q ∧ 2 ≤ p
  | 0 => ⟨3, 2, [1], rfl, by decide, le_refl _, by norm_num⟩
  | m + 1 => by
    obtain ⟨p, q, rest, h, hcop, hq, hp⟩ := hist_inv m
    have hok := next_ok p q rest hcop hq hp
    obtain ⟨hk0, -, hkp, hkq⟩ := hok
    refine ⟨next (p :: q :: rest), p, q :: rest, by rw [hist, h], hkp, hp, ?_⟩
    have := Nat.le_of_dvd hk0 (Nat.gcd_dvd_left (next (p :: q :: rest)) q)
    omega

theorem keyPos : ∀ n, 0 < n → 0 < a n := by
  intro n hn
  unfold a
  split_ifs with h
  · exact hn
  · obtain ⟨p, q, rest, hh, -, -, hp⟩ := hist_inv (n - 3)
    rw [hh]; simp; omega

end EltQ_oeis_a387731_R1

theorem OMA.solution : OMA.R_oeis_a387731_R1.H1 := EltQ_oeis_a387731_R1.keyPos
