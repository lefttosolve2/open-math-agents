import OMAReductions.R_Erdos770_erdos_770_parts_ii_R1

-- Credit: @Oceanswave
/-! Common prime divisor lower bound on `Erdos770.h n` and `liminf = ⊤` bridge
(`Erdos770.erdos_770.parts.ii.R1.H1`). -/

open Filter

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_ii_R1.H1 := by
  intro h2
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc => ?_
  cases c with
  | top => exact (lt_irrefl ⊤ hc).elim
  | coe M =>
    let M' := max M 2
    obtain ⟨N, hN⟩ := h2 M' (le_max_right M 2)
    have hev : ∀ᶠ n : ℕ in atTop, ((M' + 1 : ℕ) : ℕ∞) ≤ Erdos770.h n := by
      rw [eventually_atTop]
      refine ⟨max N 1, fun n hn => ?_⟩
      have hnN : N ≤ n := (le_max_left N 1).trans hn
      have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
      obtain ⟨p, hp, hMp, hmod⟩ := hN n hnN
      unfold Erdos770.h
      refine le_sInf fun m hm => ?_
      cases m with
      | top => exact le_top
      | coe k =>
        by_contra hlt
        have hk_le : k ≤ M' := by
          have hk' : k < M' + 1 := by exact_mod_cast (lt_of_not_ge hlt)
          omega
        have hp_dvd_gcd : p ∣ ((Finset.Icc 2 k).image fun i => i ^ n - 1).gcd id := by
          refine Finset.dvd_gcd fun x hx => ?_
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_Icc] at hi
          have hiM : i ≤ M' := hi.2.trans hk_le
          have h1 : i ^ n % p = 1 := hmod i hi.1 hiM
          have hpow_ge1 : 1 ≤ i ^ n := one_le_pow₀ (by omega)
          have hsub : (i ^ n - 1) % p = 0 := by
            have hdiv := Nat.div_add_mod (i ^ n) p
            have : i ^ n - 1 = p * (i ^ n / p) := by omega
            rw [this, Nat.mul_mod_right]
          exact Nat.dvd_of_mod_eq_zero hsub
        have hgcd1 : ((Finset.Icc 2 k).image fun i => i ^ n - 1).gcd id = 1 := by
          simpa using hm.2
        rw [hgcd1] at hp_dvd_gcd
        exact hp.not_dvd_one hp_dvd_gcd
    have hle : ((M' + 1 : ℕ) : ℕ∞) ≤ liminf Erdos770.h atTop :=
      Filter.le_liminf_of_le (by isBoundedDefault) hev
    have hM_lt : (M : ℕ∞) < ((M' + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast (show M < M' + 1 by dsimp only [M']; omega)
    exact lt_of_lt_of_le hM_lt hle
