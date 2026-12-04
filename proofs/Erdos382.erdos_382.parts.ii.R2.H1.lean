import OMAReductions.R_Erdos382_erdos_382_parts_ii_R2

-- Credit: @Oceanswave
/-! Two-case `p ^ 2`-divisibility and `maxPrimeFac`-elimination bridge
(`Erdos382.erdos_382.parts.ii.R1.H1`). -/

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R2.H1 := by
  intro h2 k
  obtain ⟨u, v, p, hu, huv, hv, hk, hp_prime, hsmooth, hrep⟩ := h2 k
  refine ⟨u, v, ?_, hk⟩
  set P : ℕ := ∏ m ∈ Finset.Icc u v, m
  have hp2_dvd : p ^ 2 ∣ P := by
    rcases hrep with ⟨m, hm, hpm⟩ | ⟨m₁, hm₁, m₂, hm₂, hne, hpm₁, hpm₂⟩
    · exact hpm.trans (Finset.dvd_prod_of_mem _ hm)
    · have h1 : P = m₁ * ∏ m ∈ (Finset.Icc u v).erase m₁, m :=
        (Finset.mul_prod_erase (Finset.Icc u v) id hm₁).symm
      have hm₂_er : m₂ ∈ (Finset.Icc u v).erase m₁ := Finset.mem_erase.mpr ⟨hne.symm, hm₂⟩
      have h2' : p ∣ ∏ m ∈ (Finset.Icc u v).erase m₁, m :=
        hpm₂.trans (Finset.dvd_prod_of_mem _ hm₂_er)
      rw [h1, pow_two]
      exact mul_dvd_mul hpm₁ h2'
  have hP_pos : 0 < P := Finset.prod_pos fun m hm => by
    have := (Finset.mem_Icc.mp hm).1
    omega
  have hp_dvd : p ∣ P := (dvd_pow_self p (by norm_num : 2 ≠ 0)).trans hp2_dvd
  have hP_gt1 : 1 < P := lt_of_lt_of_le hp_prime.one_lt (Nat.le_of_dvd hP_pos hp_dvd)
  have hmax : Nat.maxPrimeFac P = p := by
    apply le_antisymm
    · set q : ℕ := Nat.maxPrimeFac P
      have hq_prime : q.Prime := Nat.prime_maxPrimeFac_of_one_lt P hP_gt1
      have hq_dvd : q ∣ P := Nat.maxPrimeFac_dvd
      obtain ⟨m, hm, hqm⟩ := (Prime.dvd_finsetProd_iff hq_prime.prime _).mp hq_dvd
      exact hsmooth m hm q hq_prime hqm
    · exact Nat.le_maxPrimeFac hP_pos.ne' hp_prime hp_dvd
  refine ⟨hu, huv, hv, ?_⟩
  change Nat.maxPrimeFac P ^ 2 ∣ P
  rwa [hmax]
