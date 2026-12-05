import OMAReductions.R_Erdos1093_erdos_1093_parts_i_R2

theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_i_R2.H1 := by
  intro k
  refine (Set.finite_Iic (k.factorial + k)).subset ?_
  rintro n ⟨_, hdef, hrough⟩
  rw [Erdos1093.deficiency, Finset.card_eq_one] at hdef
  obtain ⟨i, hi⟩ := hdef
  have hmem : i ∈ (Finset.range k).filter (fun j => n - j ∈ Nat.smoothNumbers (k + 1)) := by
    rw [hi]
    exact Finset.mem_singleton_self i
  rw [Finset.mem_filter, Finset.mem_range, Nat.mem_smoothNumbers'] at hmem
  obtain ⟨hik, hsm⟩ := hmem
  have hcop : (n - i).Coprime (n.choose k) := by
    refine Nat.coprime_of_dvd' fun p hp hpn hpc => ?_
    have h1 := hsm p hp hpn
    have h2 := hrough p hp hpc
    omega
  have hprod : n - i ∣ n.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hik)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod
  have hfac : n - i ∣ k.factorial := hcop.dvd_of_dvd_mul_right hprod
  have hle : n - i ≤ k.factorial := Nat.le_of_dvd (Nat.factorial_pos k) hfac
  rw [Set.mem_Iic]
  omega
