import OMAReductions.R_Erdos382_erdos_382_parts_ii_R2
-- Step Erdos382.erdos_382.parts.ii.R2.H1: hypothesis H1 of reduction Erdos382.erdos_382.parts.ii.R2
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R2.H1 := by
  intro h k
  obtain ⟨u, v, p, hu, huv, hv, hk, hp, hsm, hcase⟩ := h k
  refine ⟨u, v, ⟨hu, huv, hv, ?_⟩, hk⟩
  have hP0 : ∏ m ∈ Finset.Icc u v, m ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun m hm ↦ by have := (Finset.mem_Icc.1 hm).1; omega
  have hsq : p ^ 2 ∣ ∏ m ∈ Finset.Icc u v, m := by
    rcases hcase with ⟨m, hm, hpm⟩ | ⟨m₁, hm₁, m₂, hm₂, hne, h1, h2⟩
    · exact hpm.trans (Finset.dvd_prod_of_mem _ hm)
    · have hm₂' : m₂ ∈ (Finset.Icc u v).erase m₁ := Finset.mem_erase.2 ⟨hne.symm, hm₂⟩
      rw [← Finset.mul_prod_erase _ _ hm₁, pow_two]
      exact mul_dvd_mul h1 (h2.trans (Finset.dvd_prod_of_mem _ hm₂'))
  have hpP : p ∣ ∏ m ∈ Finset.Icc u v, m := (dvd_pow_self p two_ne_zero).trans hsq
  have hP1 : 1 < ∏ m ∈ Finset.Icc u v, m :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hpP)
  have hmax : Nat.maxPrimeFac (∏ m ∈ Finset.Icc u v, m) = p := by
    apply Nat.maxPrimeFac_eq_of_dvd_of_le _ _ (Nat.pos_of_ne_zero hP0) hp hpP
    have hq := Nat.prime_maxPrimeFac_of_one_lt _ hP1
    obtain ⟨m, hm, hqm⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1
      (Nat.maxPrimeFac_dvd (n := ∏ m ∈ Finset.Icc u v, m))
    exact hsm m hm _ hq hqm
  rw [hmax]
  exact hsq
