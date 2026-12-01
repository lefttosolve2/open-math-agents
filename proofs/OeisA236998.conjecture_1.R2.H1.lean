import OMAReductions.R_OeisA236998_conjecture_1_R2

namespace OMA

lemma a236998_split {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hs : IsSquare (x.totient * y.totient)) : 0 < OeisA236998.a (x + y) := by
  have hmem : x ∈ Finset.Icc 1 ((x + y - 1) / 2) := by
    rw [Finset.mem_Icc]
    omega
  rw [OeisA236998.a]
  apply (Finset.sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _).2
  refine ⟨x, hmem, ?_⟩
  simp [hs]

lemma a236998_pos {n : ℕ} (h : 0 < OeisA236998.a n) :
    ∃ k, 1 ≤ k ∧ k ≤ (n - 1) / 2 ∧ IsSquare (k.totient * (n - k).totient) := by
  rw [OeisA236998.a] at h
  obtain ⟨k, hk, hpos⟩ := (Finset.sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _).1 h
  rw [Finset.mem_Icc] at hk
  by_cases hs : IsSquare (k.totient * (n - k).totient)
  · exact ⟨k, hk.1, hk.2, hs⟩
  · simp [hs] at hpos

end OMA

theorem OMA.solution : OMA.R_OeisA236998_conjecture_1_R2.H1 := by
  intro n p hn hp hpn ha
  obtain ⟨k, hk1, hk2, hsq⟩ := OMA.a236998_pos ha
  have hp2 : 2 ≤ p := hp.two_le
  have hkn : 2 * k < n := by omega
  have hsplit : p * n = p * k + p * (n - k) := by
    rw [← mul_add]
    congr 1
    omega
  have hiff : p ∣ k ↔ p ∣ n - k := by
    rcases hpn with hpn | hpn
    · constructor
      · intro h
        exact Nat.dvd_sub hpn h
      · intro h
        have : k = n - (n - k) := by omega
        rw [this]
        exact Nat.dvd_sub hpn h
    · constructor
      · intro h
        exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
      · intro h
        exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  rw [hsplit]
  apply OMA.a236998_split (Nat.mul_pos (by omega) (by omega))
    (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  obtain ⟨r, hr⟩ := hsq
  by_cases hpk : p ∣ k
  · rw [Nat.totient_mul_of_prime_of_dvd hp hpk,
      Nat.totient_mul_of_prime_of_dvd hp (hiff.1 hpk)]
    exact ⟨p * r, by rw [show p * k.totient * (p * (n - k).totient) =
      p * p * (k.totient * (n - k).totient) by ring, hr]; ring⟩
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpk,
      Nat.totient_mul_of_prime_of_not_dvd hp (fun h => hpk (hiff.2 h))]
    exact ⟨(p - 1) * r, by rw [show (p - 1) * k.totient * ((p - 1) * (n - k).totient) =
      (p - 1) * (p - 1) * (k.totient * (n - k).totient) by ring, hr]; ring⟩
