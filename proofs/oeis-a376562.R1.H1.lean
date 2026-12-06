import OMAReductions.R_oeis_a376562_R1

-- Step oeis-a376562.R1.H1: hypothesis H1 of reduction oeis-a376562.R1
-- Credit: @nanami233333
-- Elementary proof of x^2 + 2 = y^3 -> x = 5, y = 3 in Z[sqrt(-2)]

private abbrev R2 := Zsqrtd (-2)

private lemma r2_norm_eq (z : R2) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

private lemma r2_norm_nonneg (z : R2) : 0 ≤ z.norm :=
  Zsqrtd.norm_nonneg (by omega) z

private lemma r2_norm_eq_zero (z : R2) : z.norm = 0 ↔ z = 0 :=
  Zsqrtd.norm_eq_zero_iff (by omega) z

private lemma r2_noZeroDivisors : NoZeroDivisors R2 where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hnorm : a.norm * b.norm = 0 := by
      rw [← Zsqrtd.norm_mul, hab, Zsqrtd.norm_zero]
    rcases mul_eq_zero.mp hnorm with ha | hb
    · exact Or.inl ((r2_norm_eq_zero a).mp ha)
    · exact Or.inr ((r2_norm_eq_zero b).mp hb)

private def nearestDiv (t N : ℤ) : ℤ := (2 * t + N) / (2 * N)

private lemma nearestDiv_bound {t N : ℤ} (hN : 0 < N) :
    4 * (t - N * nearestDiv t N) ^ 2 ≤ N ^ 2 := by
  unfold nearestDiv
  set r := (2 * t + N) % (2 * N)
  have hdiv : 2 * N * ((2 * t + N) / (2 * N)) + r = 2 * t + N :=
    Int.mul_ediv_add_emod (2 * t + N) (2 * N)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr1 : r < 2 * N := Int.emod_lt_of_pos _ (by omega)
  have heq : 2 * (t - N * ((2 * t + N) / (2 * N))) = r - N := by linarith
  have hsq : (r - N) ^ 2 ≤ N ^ 2 := by nlinarith
  nlinarith

private def r2Div (z w : R2) : R2 :=
  if w.norm = 0 then 0
  else
    let u := z * star w
    ⟨nearestDiv u.re w.norm, nearestDiv u.im w.norm⟩

private def r2Mod (z w : R2) : R2 := z - w * r2Div z w

private lemma r2Mod_norm_lt {z w : R2} (hw : w ≠ 0) :
    (r2Mod z w).norm.natAbs < w.norm.natAbs := by
  have hw0 : w.norm ≠ 0 := fun h => hw ((r2_norm_eq_zero w).mp h)
  have hwpos : 0 < w.norm := lt_of_le_of_ne (r2_norm_nonneg w) (Ne.symm hw0)
  let u := z * star w
  let q : R2 := ⟨nearestDiv u.re w.norm, nearestDiv u.im w.norm⟩
  have hdiv : r2Div z w = q := if_neg hw0
  have hmod : r2Mod z w = z - w * q := by rw [r2Mod, hdiv]
  have hwmul : w * star w = (w.norm : R2) := (Zsqrtd.norm_eq_mul_conj w).symm
  have hmul : r2Mod z w * star w = ⟨u.re - w.norm * q.re, u.im - w.norm * q.im⟩ := by
    rw [hmod, sub_mul, mul_assoc, mul_comm q (star w), ← mul_assoc, hwmul]
    apply Zsqrtd.ext <;> simp [u]
  have hnorm_mul : (r2Mod z w).norm * w.norm =
      (u.re - w.norm * q.re) ^ 2 + 2 * (u.im - w.norm * q.im) ^ 2 := by
    calc (r2Mod z w).norm * w.norm
        = (r2Mod z w).norm * (star w).norm := by rw [Zsqrtd.norm_conj]
      _ = (r2Mod z w * star w).norm := (Zsqrtd.norm_mul _ _).symm
      _ = (⟨u.re - w.norm * q.re, u.im - w.norm * q.im⟩ : R2).norm := by rw [hmul]
      _ = (u.re - w.norm * q.re) ^ 2 + 2 * (u.im - w.norm * q.im) ^ 2 := by rw [r2_norm_eq]
  have hb1 := nearestDiv_bound (t := u.re) hwpos
  have hb2 := nearestDiv_bound (t := u.im) hwpos
  have hqre : q.re = nearestDiv u.re w.norm := rfl
  have hqim : q.im = nearestDiv u.im w.norm := rfl
  rw [hqre, hqim] at hnorm_mul
  have hlt : (r2Mod z w).norm < w.norm := by nlinarith
  have hnn : 0 ≤ (r2Mod z w).norm := r2_norm_nonneg _
  zify
  rw [abs_of_nonneg hnn, abs_of_nonneg hwpos.le]
  exact hlt

private lemma r2_isPrincipalIdealRing : IsPrincipalIdealRing R2 := by
  let r2Euc : EuclideanDomain R2 := {
    quotient := r2Div
    quotient_zero := fun a => by simp [r2Div]
    remainder := r2Mod
    quotient_mul_add_remainder_eq := fun a b => by simp [r2Mod]
    r := fun a b => a.norm.natAbs < b.norm.natAbs
    r_wellFounded := InvImage.wf (fun a : R2 => a.norm.natAbs) wellFounded_lt
    remainder_lt := fun a {b} hb => r2Mod_norm_lt hb
    mul_left_not_lt := fun a {b} hb => by
      have hb0 : b.norm ≠ 0 := fun h => hb ((r2_norm_eq_zero b).mp h)
      have hbpos : 1 ≤ b.norm :=
        Int.add_one_le_iff.mpr (lt_of_le_of_ne (r2_norm_nonneg b) (Ne.symm hb0))
      have hann : 0 ≤ a.norm := r2_norm_nonneg a
      have hle : a.norm ≤ (a * b).norm := by
        rw [Zsqrtd.norm_mul]
        nlinarith
      have hnn2 : 0 ≤ (a * b).norm := r2_norm_nonneg _
      intro hlt
      zify at hlt
      rw [abs_of_nonneg hnn2, abs_of_nonneg hann] at hlt
      omega }
  exact @EuclideanDomain.to_principal_ideal_domain R2 r2Euc

private lemma r2_units_eq_pm_one (u : R2) (hu : IsUnit u) : u = 1 ∨ u = -1 := by
  have h1 : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by omega) u).mpr hu
  rw [r2_norm_eq] at h1
  have him : u.im = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
  have hre : u.re = 1 ∨ u.re = -1 := by
    have : u.re ^ 2 = 1 := by rw [him] at h1; linarith
    rcases sq_eq_one_iff.mp this with h | h <;> simp [h]
  rcases hre with h | h
  · left; apply Zsqrtd.ext <;> simp [h, him]
  · right; apply Zsqrtd.ext <;> simp [h, him]

private lemma x_y_odd_of_eq {x y p : ℕ} (hp2 : 2 ≤ p) (heq : x ^ 2 + 2 = y ^ p) :
    Odd x ∧ Odd y := by
  have hx_not_even : ¬ 2 ∣ x := by
    intro h2x
    have h4x : 4 ∣ x ^ 2 := by
      rcases h2x with ⟨k, rfl⟩
      exact ⟨k ^ 2, by ring⟩
    have h2y : 2 ∣ y := by
      apply Nat.Prime.dvd_of_dvd_pow Nat.prime_two
      rw [← heq]
      rcases h2x with ⟨k, rfl⟩
      exact ⟨2 * k ^ 2 + 1, by ring⟩
    have h4yp : 4 ∣ y ^ p := by
      have : 4 ∣ y ^ 2 := by
        rcases h2y with ⟨k, rfl⟩
        exact ⟨k ^ 2, by ring⟩
      exact dvd_trans this (Nat.pow_dvd_pow y hp2)
    have h42 : 4 ∣ 2 := (Nat.dvd_add_right h4x).mp (by rw [heq]; exact h4yp)
    omega
  have hx_odd : Odd x := Nat.not_even_iff_odd.mp fun h => hx_not_even (even_iff_two_dvd.mp h)
  have hy_not_even : ¬ 2 ∣ y := by
    intro h2y
    have h2yp : 2 ∣ y ^ p := dvd_trans h2y (dvd_pow_self y (by omega))
    rw [← heq] at h2yp
    rcases hx_odd with ⟨k, rfl⟩
    rcases h2yp with ⟨m, hm⟩
    have : (2 * k + 1) ^ 2 + 2 = 2 * (2 * k ^ 2 + 2 * k + 1) + 1 := by ring
    omega
  have hy_odd : Odd y := Nat.not_even_iff_odd.mp fun h => hy_not_even (even_iff_two_dvd.mp h)
  exact ⟨hx_odd, hy_odd⟩

private lemma r2_alpha_pow {x y p : ℕ} (hp_odd : Odd p) (hp2 : 2 ≤ p)
    (heq : x ^ 2 + 2 = y ^ p) :
    ∃ a b : ℤ, Odd a ∧ (⟨a, b⟩ : R2) ^ p = ⟨(x : ℤ), 1⟩ ∧ (y : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  have : NoZeroDivisors R2 := r2_noZeroDivisors
  have : IsDomain R2 := NoZeroDivisors.to_isDomain R2
  have : IsPrincipalIdealRing R2 := r2_isPrincipalIdealRing
  have ⟨_, hy_odd⟩ := x_y_odd_of_eq hp2 heq
  let α : R2 := ⟨(x : ℤ), 1⟩
  let α' : R2 := ⟨(x : ℤ), -1⟩
  have hmul : α * α' = ((y : ℤ) : R2) ^ p := by
    rw [← Int.cast_pow]
    apply Zsqrtd.ext
    · change (α * α').re = (y : ℤ) ^ p
      rw [Zsqrtd.re_mul]
      dsimp [α, α']
      zify at heq
      linarith
    · change (α * α').im = 0
      rw [Zsqrtd.im_mul]
      dsimp [α, α']
      ring
  have hcop : IsCoprime α α' := by
    apply isCoprime_of_irreducible_dvd
    · intro h
      have h1 := congrArg Zsqrtd.im h.1
      simp [α] at h1
    · intro z hz hzα hzα'
      have hzd : z ∣ α - α' := dvd_sub hzα hzα'
      have hdiff : α - α' = ⟨0, 2⟩ := by apply Zsqrtd.ext <;> simp [α, α']
      rw [hdiff] at hzd
      have hdn : z.norm ∣ (⟨0, 2⟩ : R2).norm := by
        rcases hzd with ⟨w, hw⟩
        exact ⟨w.norm, by rw [hw, Zsqrtd.norm_mul]⟩
      have hdn8 : z.norm ∣ 8 := by simpa [r2_norm_eq] using hdn
      have hda : z.norm ∣ α.norm := by
        rcases hzα with ⟨w, hw⟩
        exact ⟨w.norm, by rw [hw, Zsqrtd.norm_mul]⟩
      have hanorm : α.norm = (y : ℤ) ^ p := by
        rw [r2_norm_eq]
        zify at heq
        simpa [α] using heq
      rw [hanorm] at hda
      have hodd_yp : Odd ((y : ℤ) ^ p) := by exact_mod_cast Odd.pow hy_odd
      have hodd_zn : Odd z.norm := by
        rcases hda with ⟨w, hw⟩
        by_contra hev
        have h2z : (2 : ℤ) ∣ z.norm := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hev)
        have h2yp : (2 : ℤ) ∣ (y : ℤ) ^ p := dvd_trans h2z ⟨w, hw⟩
        rcases hodd_yp with ⟨m, hm⟩
        omega
      have hzn1 : z.norm = 1 := by
        have hnn := r2_norm_nonneg z
        have hnat : z.norm.natAbs ∣ 8 :=
          Int.natCast_dvd_natCast.mp (by simpa [Int.natAbs_of_nonneg hnn] using hdn8)
        have hodd_nat : Odd z.norm.natAbs := by
          rcases hodd_zn with ⟨k, hk⟩
          refine ⟨k.toNat, by omega⟩
        have h1nat : z.norm.natAbs = 1 := by
          rcases hodd_nat with ⟨k, hk⟩
          have hle : z.norm.natAbs ≤ 8 := Nat.le_of_dvd (by decide) hnat
          have : k ≤ 3 := by omega
          have hd : 2 * k + 1 ∣ 8 := hk ▸ hnat
          interval_cases k
          · exact hk
          · norm_num at hd
          · norm_num at hd
          · norm_num at hd
        omega
      exact hz.not_isUnit ((Zsqrtd.norm_eq_one_iff' (by omega) z).mp hzn1)
  obtain ⟨β, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hmul
  have hu_pm : (u : R2) = 1 ∨ (u : R2) = -1 := r2_units_eq_pm_one (u : R2) u.isUnit
  have hγ : ∃ γ : R2, γ ^ p = α := by
    rcases hu_pm with h1 | hm1
    · exact ⟨β, by rw [← hu, h1, mul_one]⟩
    · exact ⟨-β, by rw [hp_odd.neg_pow, ← hu, hm1]; ring⟩
  obtain ⟨γ, hγp⟩ := hγ
  have hnorm_eq : (γ.re ^ 2 + 2 * γ.im ^ 2) ^ p = (y : ℤ) ^ p := by
    calc (γ.re ^ 2 + 2 * γ.im ^ 2) ^ p
        = γ.norm ^ p := by rw [r2_norm_eq]
      _ = (γ ^ p).norm := (Zsqrtd.normMonoidHom.map_pow γ p).symm
      _ = α.norm := by rw [hγp]
      _ = (y : ℤ) ^ p := by
          rw [r2_norm_eq]
          zify at heq
          simpa [α] using heq
  have hy_eq : γ.re ^ 2 + 2 * γ.im ^ 2 = (y : ℤ) :=
    (pow_left_inj₀ (by positivity) (Int.natCast_nonneg y) (by omega)).mp hnorm_eq
  refine ⟨γ.re, γ.im, ?_, ?_, hy_eq.symm⟩
  · have hy_odd_z : Odd (y : ℤ) := by exact_mod_cast hy_odd
    rw [← hy_eq] at hy_odd_z
    by_contra hev
    obtain ⟨k, hk⟩ := Int.not_odd_iff_even.mp hev
    rcases hy_odd_z with ⟨m, hm⟩
    have hpar : (k + k) ^ 2 + 2 * γ.im ^ 2 = 2 * (2 * k ^ 2 + γ.im ^ 2) := by ring
    rw [hk, hpar] at hm
    omega
  · simpa using hγp

theorem OMA.solution : OMA.R_oeis_a376562_R1.H1 := by
  intro x y heq
  obtain ⟨a, b, _, hpow, hy⟩ := r2_alpha_pow (by decide : Odd 3) (by decide : 2 ≤ 3) heq
  have him : ((⟨a, b⟩ : R2) ^ 3).im = b * (3 * a ^ 2 - 2 * b ^ 2) := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two]
    simp only [Zsqrtd.im_mul, Zsqrtd.re_mul]
    ring
  have him1 : ((⟨a, b⟩ : R2) ^ 3).im = 1 := by rw [hpow]
  rw [him] at him1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one him1 with rfl | rfl
  · have ha2 : a ^ 2 = 1 := by omega
    have hy3 : y = 3 := by omega
    subst hy3
    have hx5 : x = 5 := by nlinarith
    exact ⟨hx5, rfl⟩
  · exfalso
    omega
