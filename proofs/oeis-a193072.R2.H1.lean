import OMAReductions.R_oeis_a193072_R2

namespace A9S193072
open ArithmeticFunction

lemma not_dvd_sigma {p j : ℕ} (hp : p.Prime) : ¬ p ∣ sigma 1 (p ^ j) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
  intro h
  have h1 : p ∣ ∑ i ∈ Finset.range j, p ^ (i + 1) :=
    Finset.dvd_sum (fun i _ => dvd_pow_self p (Nat.succ_ne_zero i))
  have h2 := (Nat.dvd_add_right h1).mp h
  simp only [pow_zero] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h2)

end A9S193072

theorem OMA.solution : OMA.R_oeis_a193072_R2.H1 := by
  intro N hN
  obtain ⟨_, hq, h1, hnp⟩ := hN
  refine ⟨?_, ?_⟩
  · by_contra hle
    interval_cases N <;> simp at h1
  · rintro hpp
    obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    rw [← pow_mul] at hq hnp
    have hcop : Nat.Coprime (ArithmeticFunction.sigma 1 (p ^ (k * 2))) (p ^ (k * 2)) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (A9S193072.not_dvd_sigma hp)).symm
    rw [hcop, Nat.div_one] at hq
    exact hnp hq
