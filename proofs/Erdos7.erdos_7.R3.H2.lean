import OMAReductions.R_Erdos7_erdos_7_R3

-- Step Erdos7.erdos_7.R3.H2: hypothesis H2 of reduction Erdos7.erdos_7.R3
-- Credit: @josephabickel

namespace Erdos7R3H2Proof

theorem erdos7_R3_H2 : OMA.R_Erdos7_erdos_7_R3.H2 := by
  classical
  dsimp only [OMA.R_Erdos7_erdos_7_R3.H2]
  intro p F ⟨hp, hp3, hcov, hmod, hcard2, hp_dist, huniq⟩
  obtain ⟨c₁, c₂, hc12, hfilt_eq⟩ := Finset.card_eq_two.mp hcard2
  have hc1_mem : c₁ ∈ F.filter (fun c => c.1 = p) := by rw [hfilt_eq]; simp
  have hc2_mem : c₂ ∈ F.filter (fun c => c.1 = p) := by rw [hfilt_eq]; simp
  have hc1F : c₁ ∈ F := (Finset.mem_filter.mp hc1_mem).1
  have hc1p : c₁.1 = p := (Finset.mem_filter.mp hc1_mem).2
  have hc2F : c₂ ∈ F := (Finset.mem_filter.mp hc2_mem).1
  have hc2p : c₂.1 = p := (Finset.mem_filter.mp hc2_mem).2
  let r₁ : ℤ := c₁.2
  let r₂ : ℤ := c₂.2
  let d : ℤ := r₂ - r₁
  have hndiv_d : ¬ (p : ℤ) ∣ d := by
    exact hp_dist c₂ hc2F c₁ hc1F hc2p hc1p hc12.symm
  have hcop_pd : IsCoprime (p : ℤ) d := by
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact hprime.coprime_iff_not_dvd.mpr hndiv_d
  obtain ⟨k₀, a₀, hbez_d⟩ := hcop_pd
  -- k₀ * p + a₀ * d = 1
  let core : ℕ → ℕ := fun m => if p ∣ m then m / p else m
  have hcore_not_dvd : ∀ c ∈ F, ¬ p ∣ core c.1 := by
    intro c hc
    by_cases hpc : p ∣ c.1
    · simp only [core, if_pos hpc]
      intro hpdiv
      have hsq : Squarefree c.1 := (hmod c hc).2.2
      have hpp : p * p ∣ c.1 := by
        rcases hpdiv with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hm : c.1 = p * (c.1 / p) := (Nat.mul_div_cancel' hpc).symm
        rw [hm, hq]; ring
      have hunit : IsUnit p := hsq p hpp
      exact hp.ne_one (Nat.isUnit_iff.mp hunit)
    · simp only [core, if_neg hpc]
      exact hpc
  have hcore_cop : ∀ c ∈ F, Nat.Coprime p (core c.1) := by
    intro c hc
    exact hp.coprime_iff_not_dvd.mpr (hcore_not_dvd c hc)
  let M : ℕ := ∏ c ∈ F, core c.1
  have hcop_pM_nat : Nat.Coprime p M := Nat.Coprime.prod_right fun c hc => hcore_cop c hc
  have hcop_pM : IsCoprime (p : ℤ) (M : ℤ) := (Nat.isCoprime_iff_coprime.mpr hcop_pM_nat)
  obtain ⟨s, t, hbez_M⟩ := hcop_pM
  -- s * p + t * M = 1
  let u : ℤ := a₀ * t * (M : ℤ) + s * (p : ℤ)
  have hu_mod_p : (p : ℤ) ∣ u - a₀ := by
    refine ⟨s - a₀ * s, ?_⟩
    have h1 : t * (M : ℤ) = 1 - s * (p : ℤ) := by linarith [hbez_M]
    dsimp only [u]
    linear_combination a₀ * h1
  have hu_mod_M : (M : ℤ) ∣ u - 1 := by
    refine ⟨a₀ * t - t, ?_⟩
    have h1 : s * (p : ℤ) = 1 - t * (M : ℤ) := by linarith [hbez_M]
    dsimp only [u]
    linear_combination h1
  have hud_mod_p : (p : ℤ) ∣ u * d - 1 := by
    rcases hu_mod_p with ⟨q, hq⟩
    refine ⟨q * d - k₀, ?_⟩
    linear_combination d * hq + hbez_d
  have hcop_up : IsCoprime u (p : ℤ) := by
    rcases hud_mod_p with ⟨q, hq⟩
    exact ⟨d, -q, by linear_combination hq⟩
  have hcop_uM : IsCoprime u (M : ℤ) := by
    rcases hu_mod_M with ⟨q, hq⟩
    exact ⟨1, -q, by linear_combination hq⟩
  let L : ℕ := p * M
  have hcop_uL : IsCoprime u (L : ℤ) := by
    rw [show (L : ℤ) = (p : ℤ) * (M : ℤ) by push_cast; rfl]
    exact hcop_up.mul_right hcop_uM
  obtain ⟨v, wL, hbez_uL⟩ := hcop_uL
  -- v * u + wL * L = 1
  have hc_dvd_L : ∀ c ∈ F, c.1 ∣ L := by
    intro c hc
    have hcore_dvd_M : core c.1 ∣ M := Finset.dvd_prod_of_mem (fun x => core x.1) hc
    by_cases hpc : p ∣ c.1
    · have hm : c.1 = p * core c.1 := by
        simp only [core, if_pos hpc]
        exact (Nat.mul_div_cancel' hpc).symm
      rw [hm]
      exact Nat.mul_dvd_mul_left p hcore_dvd_M
    · have hm : c.1 = core c.1 := by simp [core, hpc]
      rw [hm]
      exact dvd_mul_of_dvd_right hcore_dvd_M p
  let transform : ℕ × ℤ → ℕ × ℤ := fun c =>
    if c = c₁ then (p, 0)
    else if c = c₂ then (p, 1)
    else (c.1, u * (c.2 - r₁))
  have htr_fst : ∀ c : ℕ × ℤ, (transform c).1 = c.1 := by
    intro c
    dsimp only [transform]
    split_ifs with h1 h2
    · subst h1; exact hc1p.symm
    · subst h2; exact hc2p.symm
    · rfl
  let F' : Finset (ℕ × ℤ) := F.image transform
  have hp0_mem : (p, (0 : ℤ)) ∈ F' :=
    Finset.mem_image.mpr ⟨c₁, hc1F, by simp [transform]⟩
  have hp1_mem : (p, (1 : ℤ)) ∈ F' :=
    Finset.mem_image.mpr ⟨c₂, hc2F, by simp [transform, hc12.symm]⟩
  have hfilt' : F'.filter (fun c => c.1 = p) = {(p, (0 : ℤ)), (p, (1 : ℤ))} := by
    ext x
    simp only [Finset.mem_filter, F', Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨c, hcF, rfl⟩, hcp⟩
      rw [htr_fst] at hcp
      have hc_filt : c ∈ F.filter (fun c => c.1 = p) := Finset.mem_filter.mpr ⟨hcF, hcp⟩
      rw [hfilt_eq, Finset.mem_insert, Finset.mem_singleton] at hc_filt
      rcases hc_filt with rfl | rfl
      · left; simp [transform]
      · right; simp [transform, hc12.symm]
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_image.mp hp0_mem, rfl⟩
      · exact ⟨Finset.mem_image.mp hp1_mem, rfl⟩
  refine ⟨F', ⟨hp, hp3, ?_, ?_, ?_, ?_, ?_⟩, hp0_mem, hp1_mem⟩
  · -- Covering
    intro z
    obtain ⟨c, hcF, hcdvd⟩ := hcov (v * z + r₁)
    refine ⟨transform c, Finset.mem_image.mpr ⟨c, hcF, rfl⟩, ?_⟩
    have hcL : (c.1 : ℤ) ∣ (L : ℤ) := Int.ofNat_dvd.mpr (hc_dvd_L c hcF)
    have huv1 : (c.1 : ℤ) ∣ (v * u - 1) := by
      have : v * u - 1 = -wL * (L : ℤ) := by linear_combination hbez_uL
      rw [this]
      exact dvd_mul_of_dvd_right hcL (-wL)
    have hbase : (c.1 : ℤ) ∣ z - u * (c.2 - r₁) := by
      have h1 : (c.1 : ℤ) ∣ u * ((v * z + r₁) - c.2) := dvd_mul_of_dvd_right hcdvd u
      have h2 : (c.1 : ℤ) ∣ (v * u - 1) * z := dvd_mul_of_dvd_left huv1 z
      have heq : z - u * (c.2 - r₁) = u * ((v * z + r₁) - c.2) - (v * u - 1) * z := by ring
      rw [heq]
      exact dvd_sub h1 h2
    dsimp only [transform]
    split_ifs with h1 h2
    · subst h1
      rw [hc1p] at hbase
      simpa [r₁] using hbase
    · subst h2
      rw [hc2p] at hbase
      have heq : z - 1 = (z - u * (c.2 - r₁)) + (u * d - 1) := by dsimp only [d, r₂]; ring
      rw [heq]
      exact dvd_add hbase hud_mod_p
    · exact hbase
  · -- Moduli properties
    intro c' hc'
    rcases Finset.mem_image.mp hc' with ⟨c, hcF, rfl⟩
    rw [htr_fst]
    exact hmod c hcF
  · -- Card of p-filter = 2
    rw [hfilt']
    exact Finset.card_pair (by intro h; cases h)
  · -- Distinct mod p
    intro a ha b hb hap hbp hab
    have ha' : a ∈ F'.filter (fun c => c.1 = p) := Finset.mem_filter.mpr ⟨ha, hap⟩
    have hb' : b ∈ F'.filter (fun c => c.1 = p) := Finset.mem_filter.mpr ⟨hb, hbp⟩
    rw [hfilt', Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd rfl hab
    · intro hdiv
      have : (p : ℤ) ∣ 1 := by simpa using hdiv.neg_right
      have hle := Int.le_of_dvd (by decide) this
      omega
    · intro hdiv
      have : (p : ℤ) ∣ 1 := by simpa using hdiv
      have hle := Int.le_of_dvd (by decide) this
      omega
    · exact absurd rfl hab
  · -- Uniqueness for non-p moduli
    intro a ha b hb hab_fst hap
    rcases Finset.mem_image.mp ha with ⟨c, hcF, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨d', hdF, rfl⟩
    rw [htr_fst, htr_fst] at hab_fst
    rw [htr_fst] at hap
    have hcd : c = d' := huniq c hcF d' hdF hab_fst hap
    rw [hcd]

end Erdos7R3H2Proof

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H2 :=
  Erdos7R3H2Proof.erdos7_R3_H2
