import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1

-- Step Erdos677.erdos_677.R1.H4.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R1.H4.R1

/-! A prime p dividing lcm(n+1..n+k) divides the product of n+1..n+k, hence one of them, so p <= n + k; a prime factor p > n + k of the upper lcm therefore separates the two lcms. -/

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1.H1 := by
  intro m n k _ _ ⟨p, hp, hpn, hpd⟩ heq
  rw [heq] at hpd
  unfold Finset.lcmInterval at hpd
  have h1 : (Finset.Ioc n (n + k)).lcm id ∣ ∏ x ∈ Finset.Ioc n (n + k), x :=
    Finset.lcm_dvd (fun x hx => Finset.dvd_prod_of_mem (fun y : ℕ => y) hx)
  obtain ⟨x, hx, hpx⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun y : ℕ => y)).mp (dvd_trans hpd h1)
  rw [Finset.mem_Ioc] at hx
  have := Nat.le_of_dvd (by omega) hpx
  omega
