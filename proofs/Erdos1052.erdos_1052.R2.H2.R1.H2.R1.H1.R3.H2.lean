import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3

/-! Any odd prime divisor r of 1 + p (p in S) divides the balanced RHS, hence r = q or r in S. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3.H2 := by
  intro q e a S hq hq2 ha hS hbal p hp r hr hr3 hrp
  have hr_lhs : r ∣ (1 + 2 ^ a) * (1 + q ^ e) * (∏ x ∈ S, (1 + x)) := by
    have hprod : 1 + p ∣ ∏ x ∈ S, (1 + x) := Finset.dvd_prod_of_mem _ hp
    exact dvd_mul_of_dvd_right (hrp.trans hprod) _
  rw [hbal] at hr_lhs
  have hr2 : ¬ r ∣ 2 ^ (a + 1) := by
    intro h2
    have h2' : r ∣ 2 := hr.dvd_of_dvd_pow h2
    have := Nat.le_of_dvd (by omega) h2'
    omega
  rcases hr.dvd_mul.mp hr_lhs with h1 | h2
  · rcases hr.dvd_mul.mp h1 with h2pow | hqe
    · exact absurd h2pow hr2
    · left
      have hq' : r ∣ q := hr.dvd_of_dvd_pow hqe
      exact (hq.eq_one_or_self_of_dvd r hq').resolve_left hr.ne_one
  · right
    obtain ⟨x, hxS, hrx⟩ := (hr.prime.dvd_finsetProd_iff _).mp h2
    have hx_prime := (hS x hxS).1
    have hreq : r = x := (hx_prime.eq_one_or_self_of_dvd r hrx).resolve_left hr.ne_one
    rwa [hreq]
