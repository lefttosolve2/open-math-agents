import OMAReductions.R_wp_de_polignac_s_conjecture_R1

/-! Proves the implication `H1`: given, for every half-gap `k ≥ 1` and every bound `M`, an odd
prime `p ≥ M` with `p + 2k` prime and every odd interior point `p + 2j` (`1 ≤ j < k`) composite,
each even gap `n = 2k` occurs above every bound. Interior points `q` with `q - p` even are of the
form `p + 2j`; the others are even numbers larger than `2`, hence not prime. -/

namespace OMAPolignacH1

theorem interior_not_prime (p k q : ℕ) (hp : p % 2 = 1) (hp2 : p.Prime)
    (hj : ∀ j : ℕ, 1 ≤ j → j < k → ¬ (p + 2 * j).Prime) (h1 : p < q) (h2 : q < p + 2 * k) :
    ¬ q.Prime := by
  intro hq
  rcases Nat.even_or_odd (q - p) with ⟨j, hj'⟩ | hodd
  · apply hj j (by omega) (by omega)
    have : q = p + 2 * j := by omega
    rw [← this]; exact hq
  · have hqe : Even q := by
      obtain ⟨t, ht⟩ := hodd
      exact ⟨t + (p + 1) / 2, by omega⟩
    have := (hq.even_iff).1 hqe
    have := hp2.two_le
    omega

end OMAPolignacH1

theorem OMA.solution : OMA.R_wp_de_polignac_s_conjecture_R1.H1 := by
  intro h n hn hev
  obtain ⟨k, hk⟩ := hev
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hM, hp, hpp, hpk, hj⟩ := h k (by omega) (a + 1)
  refine ⟨p, ⟨hpp, ?_, ?_⟩, by omega⟩
  · have : p + n = p + 2 * k := by omega
    rw [this]; exact hpk
  · intro q h1 h2
    exact OMAPolignacH1.interior_not_prime p k q hp hpp hj h1 (by omega)
