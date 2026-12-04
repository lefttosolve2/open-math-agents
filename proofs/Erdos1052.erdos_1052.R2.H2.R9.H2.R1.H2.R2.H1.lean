import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2

theorem OMA.aux_sq_not_dvd_prod (r : ℕ) (hr : r.Prime) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ¬ r * r ∣ ∏ p ∈ S, p := by
  intro h
  have h1 : r ∣ ∏ p ∈ S, p := (Dvd.intro _ rfl).trans h
  obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hr) _).mp h1
  have hqe : r = q := (Nat.prime_dvd_prime_iff_eq hr (hS q hq)).mp hrq
  subst hqe
  rw [← Finset.mul_prod_erase S (fun p => p) hq] at h
  have h2 : r ∣ ∏ p ∈ S.erase r, p := Nat.dvd_of_mul_dvd_mul_left hr.pos h
  obtain ⟨q', hq', hrq'⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hr) _).mp h2
  have hq'S := Finset.mem_erase.mp hq'
  have : r = q' := (Nat.prime_dvd_prime_iff_eq hr (hS q' hq'S.2)).mp hrq'
  exact hq'S.1 this.symm

theorem OMA.aux_main : ∀ (a c : ℕ) (S : Finset ℕ), 0 < c → (∀ p ∈ S, p.Prime) →
    (∏ p ∈ S, (1+p)) ∣ 2^(a+1)*c*(∏ p ∈ S, p) →
    let f := fun p : ℕ => (ordCompl[2] (1+p)).minFac
    Set.InjOn f (↑(S.filter (fun p => max 2 c < f p)) : Set ℕ) := by
  intro a c S hc hS hdvd f x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_filter] at hx hy
  by_contra hne
  have hfx : max 2 c < (ordCompl[2] (1+x)).minFac := hx.2
  have hfy : max 2 c < (ordCompl[2] (1+y)).minFac := hy.2
  have hxy' : (ordCompl[2] (1+x)).minFac = (ordCompl[2] (1+y)).minFac := hxy
  have hr2 : 2 < (ordCompl[2] (1+x)).minFac := lt_of_le_of_lt (le_max_left 2 c) hfx
  have hrc : c < (ordCompl[2] (1+x)).minFac := lt_of_le_of_lt (le_max_right 2 c) hfx
  have hne1 : ordCompl[2] (1+x) ≠ 1 := by
    intro h1
    rw [h1, Nat.minFac_one] at hr2
    omega
  have hr : ((ordCompl[2] (1+x)).minFac).Prime := Nat.minFac_prime hne1
  have hdx : (ordCompl[2] (1+x)).minFac ∣ 1 + x :=
    (Nat.minFac_dvd _).trans (Nat.ordCompl_dvd (1+x) 2)
  have hdy : (ordCompl[2] (1+x)).minFac ∣ 1 + y := by
    rw [hxy']
    exact (Nat.minFac_dvd _).trans (Nat.ordCompl_dvd (1+y) 2)
  have hprod : (1 + x) * (1 + y) ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.mul_prod_erase S (fun p => 1 + p) hx.1]
    exact Nat.mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun p => 1 + p)
      (Finset.mem_erase.mpr ⟨fun h => hne h.symm, hy.1⟩))
  have hsq : (ordCompl[2] (1+x)).minFac * (ordCompl[2] (1+x)).minFac ∣ 2^(a+1)*c*(∏ p ∈ S, p) :=
    ((Nat.mul_dvd_mul hdx hdy).trans hprod).trans hdvd
  have hcop2 : Nat.Coprime ((ordCompl[2] (1+x)).minFac) (2^(a+1)*c) := by
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow_right
      rw [Nat.Prime.coprime_iff_not_dvd hr]
      intro h
      have := Nat.le_of_dvd (by norm_num) h
      omega
    · rw [Nat.Prime.coprime_iff_not_dvd hr]
      intro h
      have := Nat.le_of_dvd hc h
      omega
  have hcop : Nat.Coprime ((ordCompl[2] (1+x)).minFac * (ordCompl[2] (1+x)).minFac) (2^(a+1)*c) :=
    Nat.Coprime.mul_left hcop2 hcop2
  exact OMA.aux_sq_not_dvd_prod _ hr S hS (hcop.dvd_of_dvd_mul_left hsq)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2.H1 := OMA.aux_main
