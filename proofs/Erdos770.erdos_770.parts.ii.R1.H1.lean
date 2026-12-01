import OMAReductions.R_Erdos770_erdos_770_parts_ii_R1

open Filter

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_ii_R1.H1 := by
  intro h
  apply Filter.Tendsto.liminf_eq
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro M
  obtain ⟨N,hN⟩ := h (max M 2) (le_max_right _ _)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨p,hp,hlarge,vals⟩ := hN n hn
  suffices (↑(M+1):ℕ∞) ≤ Erdos770.h n by
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self M) this
  apply le_sInf
  intro z hz
  by_cases top : z=⊤
  · simp [top]
  lift z to ℕ using top
  change 2<(z:ℕ∞) ∧ ((Finset.Icc 2 z).image fun i => i^n-1).gcd id=1 at hz
  by_contra! bad
  have zm : z ≤ M := by exact_mod_cast (Nat.le_of_lt_succ (by exact_mod_cast bad) : z ≤ M)
  have dv : p ∣ ((Finset.Icc 2 z).image fun i => i^n-1).gcd id := by
    apply Finset.dvd_gcd_iff.mpr
    intro b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨li,ui⟩ := Finset.mem_Icc.mp hi
    have modp : 1 ≡ i^n [MOD p] := by
      change 1%p = i^n%p
      rw [Nat.mod_eq_of_lt hp.one_lt,vals i li (ui.trans (zm.trans (le_max_left _ _)))]
    exact modp.dvd'
  rw [hz.2] at dv
  exact hp.not_dvd_one dv
