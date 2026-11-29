import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H2_R2.H1 := by
  intro m u S _ hp he q hq x hx y hy hqx hqy
  by_contra hxy
  have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
  have htwo : q * q ∣ ∏ p ∈ S, (1+p) := by
    rw [← S.mul_prod_erase (fun p => 1+p) hx]
    apply mul_dvd_mul (by simpa [Nat.add_comm] using hqx)
    exact dvd_trans (by simpa [Nat.add_comm] using hqy : q ∣ 1+y)
      (Finset.dvd_prod_of_mem (fun p => 1+p) hy')
  have hd := dvd_trans htwo (dvd_mul_left (∏ p ∈ S, (1+p)) u)
  rw [he, ← S.mul_prod_erase (fun p => p) hq] at hd
  have hrest : q ∣ m * ∏ p ∈ S.erase q, p := by
    apply Nat.dvd_of_mul_dvd_mul_left (hp q hq).1.pos
    simpa only [mul_left_comm] using hd
  have hprod := ((hp q hq).1.dvd_mul.mp hrest).resolve_left (hp q hq).2
  obtain ⟨p, hmem, hdiv⟩ := ((hp q hq).1.prime.dvd_finsetProd_iff (fun p => p)).mp hprod
  obtain ⟨hne, hpS⟩ := Finset.mem_erase.mp hmem
  exact hne ((Nat.dvd_prime_two_le (hp p hpS).1 (hp q hq).1.two_le).mp hdiv).symm
