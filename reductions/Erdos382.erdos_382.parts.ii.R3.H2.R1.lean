import OMAReductions.R_Erdos382_erdos_382_parts_ii_R3

namespace OMA.R_Erdos382_erdos_382_parts_ii_R3_H2_R1

/-- A composite divisor just above the square root bounds all prime factors. -/
def H1 : Prop :=
  ∀ p m d : ℕ, 0 < m → m < p^2 → d ∣ m → p < d → d ≤ 2*p →
    ¬ d.Prime → ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p

/-- Simultaneous divisors in a dyadic interval for shifts of a prime square. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ n < p^2 ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ d : ℕ, d ∣ p^2 - i ∧ p < d ∧ d ≤ 2*p ∧ ¬ d.Prime

theorem divisor_bound : H1 := by
  intro p m d hm hsq hd hpd hdp hcomp q hq hqm
  obtain ⟨a, rfl⟩ := hd
  rcases hq.dvd_mul.mp hqm with h | h
  · obtain ⟨b, hb⟩ := h
    have hb2 : 2 ≤ b := by
      by_contra! hsmall
      interval_cases b
      · simp at hb
        omega
      · simp at hb
        exact hcomp (hb.symm ▸ hq)
    have := Nat.mul_le_mul_left q hb2
    omega
  · have ha := Nat.le_of_dvd (show 0 < a by
      by_contra! hzero
      simp [show a = 0 by omega] at hm) h
    by_contra! hlarge
    exact (not_le_of_gt hsq) (by rw [pow_two]; exact Nat.mul_le_mul hpd.le (by omega))

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_ii_R3.H2 := by
  intro bound shifts k _
  obtain ⟨p, hp, hn, hs⟩ := shifts (k+1)
  let u := p^2 - (k+1)
  have hu : 1 ≤ u := by unfold u; omega
  have hv : 2 ≤ p^2 := by omega
  refine ⟨u, p^2, ⟨hu, Nat.sub_le _ _, hv, ?_⟩, by unfold u; omega⟩
  let P := ∏ m ∈ Finset.Icc u (p^2), m
  have hdiv : p^2 ∣ P := Finset.dvd_prod_of_mem (fun m : ℕ => m)
    (Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩)
  have hpos : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm => by
    have := (Finset.mem_Icc.mp hm).1
    omega
  have hlo := Nat.le_maxPrimeFac hpos hp (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hdiv)
  have hq := Nat.prime_maxPrimeFac_of_one_lt P
    (lt_of_lt_of_le (show 1 < p^2 from hv) (Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hdiv))
  have hhi : P.maxPrimeFac ≤ p := by
    obtain ⟨m, hm, hqm⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp
      (show P.maxPrimeFac ∣ ∏ m ∈ Finset.Icc u (p^2), m from Nat.maxPrimeFac_dvd)
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hm
    rcases hr.eq_or_lt with rfl | hlt
    · exact Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow hqm)
    · unfold u at hl
      obtain ⟨d, hd, hpd, hdp, hc⟩ := hs (p^2-m) (by omega) (by omega)
      rw [Nat.sub_sub_self hlt.le] at hd
      exact bound p m d (by omega) hlt hd hpd hdp hc _ hq hqm
  change P.maxPrimeFac ^ 2 ∣ P
  rwa [le_antisymm hhi hlo]

end OMA.R_Erdos382_erdos_382_parts_ii_R3_H2_R1
