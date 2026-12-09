import OMAReductions.R_Erdos1052_erdos_1052_R47

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R47.H1 := by
  have hpart1 : ∀ x : ℕ, 1 ≤ x →
      let phi18 := (x ^ 3 - 1) * x ^ 3 + 1
      1 + x ^ 9 = (1 + x ^ 3) * phi18 ∧
      Nat.gcd (1 + x ^ 3) phi18 ∣ 3 ∧
      ¬ 9 ∣ phi18 ∧
      (∀ r : ℕ, r.Prime → r ≠ 3 → r ∣ phi18 → r % 18 = 1 ∧ 19 ≤ r) ∧
      (2 ≤ x → ∃ r : ℕ, r.Prime ∧ r ∣ phi18 ∧ r % 18 = 1 ∧ 19 ≤ r) := by
    intro x hx
    set phi18 := (x ^ 3 - 1) * x ^ 3 + 1
    have hphiz : (phi18 : ℤ) = (x : ℤ) ^ 6 - (x : ℤ) ^ 3 + 1 := by
      dsimp [phi18]; zify [Nat.one_le_pow 3 x hx]; ring
    have hid : 1 + x ^ 9 = (1 + x ^ 3) * phi18 := by
      zify; rw [hphiz]; ring
    have hgcd3 : Nat.gcd (1 + x ^ 3) phi18 ∣ 3 := by
      have h1 : (Nat.gcd (1 + x ^ 3) phi18 : ℤ) ∣ ((1 + x ^ 3 : ℕ) : ℤ) := mod_cast Nat.gcd_dvd_left _ _
      have h2 : (Nat.gcd (1 + x ^ 3) phi18 : ℤ) ∣ (phi18 : ℤ) := mod_cast Nat.gcd_dvd_right _ _
      exact_mod_cast (show (Nat.gcd (1 + x ^ 3) phi18 : ℤ) ∣ 3 from
        (show (3 : ℤ) = phi18 - (1 + x ^ 3 : ℕ) * ((x : ℤ) ^ 3 - 2) by rw [hphiz]; push_cast; ring) ▸
          dvd_sub h2 (h1.mul_right _))
    have hnot9 : ¬ 9 ∣ phi18 := fun h9 => by
      have hz : ((x : ZMod 9)) ^ 6 - (x : ZMod 9) ^ 3 + 1 = 0 := by
        have : ((phi18 : ℤ) : ZMod 9) = 0 := by simpa using (ZMod.natCast_eq_zero_iff phi18 9).mpr h9
        rw [hphiz] at this; push_cast at this; exact this
      exact absurd hz (by generalize (x : ZMod 9) = a; revert a; decide)
    have hmod18 : ∀ r : ℕ, r.Prime → r ≠ 3 → r ∣ phi18 → r % 18 = 1 ∧ 19 ≤ r := by
      intro r hr hr3 hrd
      have hpoly : (x : ZMod r) ^ 6 - (x : ZMod r) ^ 3 + 1 = 0 := by
        have : ((phi18 : ℤ) : ZMod r) = 0 := by simpa using (ZMod.natCast_eq_zero_iff phi18 r).mpr hrd
        rw [hphiz] at this; push_cast at this; exact this
      have hr2 : r ≠ 2 := by
        rintro rfl; exact absurd hpoly (by generalize (x : ZMod 2) = a; revert a; decide)
      have : Fact r.Prime := ⟨hr⟩
      have hpow9 : (-(x : ZMod r)) ^ 9 = 1 := by linear_combination -((x : ZMod r) ^ 3 + 1) * hpoly
      have hne0 : -(x : ZMod r) ≠ 0 := fun h0 => by simp [h0] at hpow9
      have hne3 : (-(x : ZMod r)) ^ 3 ≠ 1 := fun h1 => by
        have h30 : (3 : ZMod r) = 0 := by linear_combination hpoly + ((x : ZMod r) ^ 3 - 2) * h1
        exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp
          ((ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using h30)))
      let u : (ZMod r)ˣ := Units.mk0 (-(x : ZMod r)) hne0
      have hu9 : u ^ 9 = 1 := Units.ext hpow9
      have hu3 : u ^ 3 ≠ 1 := fun h => hne3 (congrArg Units.val h)
      have hord : orderOf u = 9 := by
        have hdvd := orderOf_dvd_of_pow_eq_one hu9
        have := Nat.le_of_dvd (by decide) hdvd
        have := orderOf_pos u
        have : ¬ orderOf u ∣ 3 := fun h => hu3 (orderOf_dvd_iff_pow_eq_one.mp h)
        interval_cases h : orderOf u <;> simp_all
      have h9dvd : 9 ∣ r - 1 := by
        simpa [hord, ZMod.card_units_eq_totient, Nat.totient_prime hr] using orderOf_dvd_card (x := u)
      have := hr.eq_two_or_odd.resolve_left hr2
      have := hr.two_le
      exact ⟨by omega, by omega⟩
    refine ⟨hid, hgcd3, hnot9, hmod18, fun hx2 => ?_⟩
    have hphi_ge : 57 ≤ phi18 := by
      have : 8 ≤ x ^ 3 := by simpa using Nat.pow_le_pow_left hx2 3
      have := Nat.mul_le_mul (by omega : 7 ≤ x ^ 3 - 1) this
      dsimp [phi18]; omega
    set q := if 3 ∣ phi18 then phi18 / 3 else phi18
    have hqdvd : q ∣ phi18 := by dsimp [q]; split_ifs with h3; exact Nat.div_dvd_of_dvd h3; exact dvd_rfl
    have hq3 : ¬ 3 ∣ q := by
      dsimp [q]; split_ifs with h3
      · rintro ⟨t, ht⟩; exact hnot9 ⟨t, by omega⟩
      · exact h3
    have hq2 : 2 ≤ q := by dsimp [q]; split_ifs <;> omega
    let r := q.minFac
    have hrp : r.Prime := Nat.minFac_prime (by omega)
    have hrq : r ∣ q := Nat.minFac_dvd q
    have hrphi : r ∣ phi18 := hrq.trans hqdvd
    obtain ⟨hrm, hr19⟩ := hmod18 r hrp (fun h => hq3 (h ▸ hrq)) hrphi
    exact ⟨r, hrp, hrphi, hrm, hr19⟩
  refine ⟨hpart1, fun n hn hprod p hp h9p => ?_⟩
  have hpp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ := h9p
  have hk1 : 1 ≤ k := by
    have := hpp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp); omega
  obtain ⟨hid, _, _, _, hex⟩ := hpart1 (p ^ k) (Nat.one_le_pow _ _ hpp.pos)
  obtain ⟨r, hrp, hrphi, hrm, hr19⟩ :=
    hex (hpp.two_le.trans (by simpa using Nat.pow_le_pow_right hpp.pos hk1))
  have hr1pe : r ∣ 1 + p ^ n.factorization p := by
    rw [hk, mul_comm, pow_mul, hid]; exact hrphi.trans (dvd_mul_left _ _)
  have hr2n : r ∣ 2 * n := hr1pe.trans (hprod ▸ Finset.dvd_prod_of_mem _ hp)
  have hcop : Nat.Coprime r 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun ⟨t, ht⟩ => by omega).symm
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hrp, hcop.dvd_of_dvd_mul_left hr2n, hn.ne'⟩, hrm, hr19, hr1pe⟩
