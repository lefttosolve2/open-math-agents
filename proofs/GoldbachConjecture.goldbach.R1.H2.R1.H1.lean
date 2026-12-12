import OMAReductions.R_GoldbachConjecture_goldbach_R1_H2_R1

-- @Oceanswave's mod-six sieve proof, streamlined by LocalSymmetry.
private lemma P {k : ℕ} (hk : 2 ≤ k) (hc : k.Coprime 6)
    (h : ∀ r : ℕ, r.Prime → 5 ≤ r → r^2 ≤ k → ¬ r ∣ k) : Prime k := by
  apply Nat.prime_iff.1
  by_contra hn
  have hp := Nat.minFac_prime (show k ≠ 1 by omega)
  have hd := k.minFac_dvd
  have := hc.coprime_dvd_left hd
  apply h _ hp _ (Nat.minFac_sq_le_self (by omega) hn) hd
  by_contra! h5
  interval_cases k.minFac <;> norm_num at *

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R1_H2_R1.H1 := by
  rintro hs n hn ⟨m,rfl⟩
  obtain ⟨p,b,c,h|h,q,s,t⟩ := hs m (by omega)
  all_goals refine ⟨p,_,?_,P (by omega) q t,by omega⟩
  exacts [h ▸ Nat.prime_iff.1 Nat.prime_three, P (by omega) h s]
