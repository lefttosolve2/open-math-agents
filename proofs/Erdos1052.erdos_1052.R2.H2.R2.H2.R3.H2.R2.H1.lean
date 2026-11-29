import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R2.H1 := by
  intro Y t hne hsmall
  have hn : 1 + t ≠ 0 := by omega
  have hpos := Nat.ordCompl_pos 2 hn
  have hge : 2 ≤ ordCompl[2] (1 + t) := by omega
  have hlarge : ∀ p : ℕ, p.Prime → p ∣ ordCompl[2] (1 + t) → Y < p := by
    intro p hp hd
    have hp2 : p ≠ 2 := by
      intro heq
      subst p
      exact Nat.not_dvd_ordCompl Nat.prime_two hn hd
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    by_contra h
    apply hsmall
    exact ⟨p, Finset.mem_Icc.mpr ⟨hp3, by omega⟩, hp, dvd_trans hd (Nat.ordCompl_dvd (1 + t) 2)⟩
  by_cases hp : (ordCompl[2] (1 + t)).Prime
  · exact Or.inl ⟨hp, hlarge _ hp (dvd_refl _)⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hge).mp hp
    have ha1 : a ≠ 1 := by intro h; subst a; simp at hab; omega
    have hb1 : b ≠ 1 := by intro h; subst b; simp at hab; omega
    obtain ⟨v, hv, hva⟩ := Nat.exists_prime_and_dvd ha1
    obtain ⟨w, hw, hwb⟩ := Nat.exists_prime_and_dvd hb1
    have hvw : v * w ∣ ordCompl[2] (1 + t) := by rw [← hab]; exact Nat.mul_dvd_mul hva hwb
    have hvn : v ∣ ordCompl[2] (1 + t) := dvd_trans (dvd_mul_right v w) hvw
    have hwn : w ∣ ordCompl[2] (1 + t) := dvd_trans (dvd_mul_left w v) hvw
    exact Or.inr ⟨v, w, hv, hw, hlarge v hv hvn, hlarge w hw hwn, hvw⟩
