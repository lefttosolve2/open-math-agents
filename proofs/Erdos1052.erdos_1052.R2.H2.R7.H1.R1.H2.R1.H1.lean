import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H2_R1.H1 := by
  intro S d u v factors balance p hp hv hu
  obtain ⟨prime, hpd⟩ := factors p hp
  obtain ⟨k, rfl⟩ := hv
  rw [← Finset.mul_prod_erase S (fun q : ℕ => q) hp] at balance
  have cancel : u * k = d * (∏ q ∈ S.erase p, q) := by
    apply Nat.eq_of_mul_eq_mul_left prime.pos
    simpa only [mul_left_comm, mul_assoc, mul_comm] using balance
  have divides := dvd_mul_of_dvd_left hu k
  rw [cancel] at divides
  have rest := (prime.dvd_mul.mp divides).resolve_left hpd
  obtain ⟨q, hq, hpq⟩ := (prime.prime.dvd_finsetProd_iff id).mp rest
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
  exact hne (((Nat.dvd_prime (factors q hmem).1).mp hpq).resolve_left prime.ne_one).symm
