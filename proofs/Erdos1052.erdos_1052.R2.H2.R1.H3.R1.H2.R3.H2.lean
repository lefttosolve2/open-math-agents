import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3

-- Credit: @sn31122
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3.H2 := by
  intro D k a T _hD _ha hT heq p hp r hr hr3 hr_dvd
  have h1 : r ∣ (2 ^ a + 1) * ∏ x ∈ T, (1 + x) :=
    dvd_mul_of_dvd_right (dvd_trans hr_dvd (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)) _
  rw [heq] at h1
  rcases hr.dvd_mul.mp h1 with h2 | hprod
  · rcases hr.dvd_mul.mp h2 with hpow2 | hD
    · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow hpow2
      have : r ≤ 2 := Nat.le_of_dvd (by omega) hr2
      omega
    · exact Or.inl hD
  · rcases (Prime.dvd_finsetProd_iff hr.prime _).mp hprod with ⟨x, hxT, hrx⟩
    rcases (hT x hxT).1.eq_one_or_self_of_dvd r hrx with hr1 | rfl
    · omega
    · exact Or.inr hxT
