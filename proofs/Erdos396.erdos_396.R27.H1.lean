import OMAReductions.R_Erdos396_erdos_396_R27

-- Step Erdos396.erdos_396.R27.H1: hypothesis H1 of reduction Erdos396.erdos_396.R27
-- Credit: @ryanchard

namespace OMA.P_Erdos396_R27_H1

lemma part1 (n p : ℕ) (hn : 3 ≤ n) (hp : p.Prime) (h3 : 2 * n < 3 * p) (hpn : p ≤ n) :
    (n.centralBinom).factorization p = 0 ∧ ¬ p ∣ n.centralBinom := by
  have h0 := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hpn h3
  refine ⟨h0, ?_⟩
  intro hd
  have := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mp hd
  omega

lemma part2 (k n p : ℕ) (hk : k < n) (hp : p.Prime) (h3 : 2 * n < 3 * p) :
    p ∣ n.descFactorial (k + 1) ↔ p ∈ Finset.Icc (n - k) n := by
  rw [Nat.descFactorial_eq_prod_range, Prime.dvd_finsetProd_iff hp.prime, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, hd⟩
    rw [Finset.mem_range] at hi
    obtain ⟨j, hj⟩ := hd
    have hp2 := hp.two_le
    rcases j with _ | _ | j
    · omega
    · omega
    · have : p * (j + 1 + 1) ≥ p * 2 := Nat.mul_le_mul_left _ (by omega)
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨n - p, Finset.mem_range.mpr (by omega), ?_⟩
    rw [show n - (n - p) = p by omega]

end OMA.P_Erdos396_R27_H1

open OMA.P_Erdos396_R27_H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R27.H1 := by
  refine ⟨part1, part2, ?_⟩
  intro k n hn hk h3k hdvd m hm hmp
  have hm' := Finset.mem_Icc.mp hm
  have h3 : 2 * n < 3 * m := by omega
  have hmd : m ∣ n.descFactorial (k + 1) := (part2 k n m hk hmp h3).mpr hm
  exact (part1 n m hn hmp h3 hm'.2).2 (hmd.trans hdvd)
