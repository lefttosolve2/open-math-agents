import OMAStatements.S_arxiv_2312_13914

private lemma nat_coprime_mul_eq_sq_left {a b c : ℕ} (hcop : Nat.Coprime a b) (hmul : a * b = c ^ 2) :
    ∃ u : ℕ, a = u ^ 2 := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  · set u := Nat.gcd a c
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero ha)
    have hcop_div : Nat.Coprime (a / u) (c / u) := Nat.coprime_div_gcd_div_gcd hu_pos
    have hcop_sq : Nat.Coprime ((a / u) ^ 2) ((c / u) ^ 2) := (hcop_div.pow_left 2).pow_right 2
    have ha_eq : a = u * (a / u) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)).symm
    have hc_eq : c = u * (c / u) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)).symm
    have h1 : Nat.gcd (a ^ 2) (c ^ 2) = u ^ 2 := by
      conv_lhs => rw [ha_eq, hc_eq, mul_pow, mul_pow]
      rw [Nat.gcd_mul_left, hcop_sq.gcd_eq_one, mul_one]
    have h2 : Nat.gcd (a ^ 2) (c ^ 2) = a := by
      rw [← hmul, sq, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    exact ⟨u, by linarith⟩

private lemma nat_coprime_mul_eq_sq {a b c : ℕ} (hcop : Nat.Coprime a b) (hmul : a * b = c ^ 2) :
    (∃ u : ℕ, a = u ^ 2) ∧ (∃ v : ℕ, b = v ^ 2) :=
  ⟨nat_coprime_mul_eq_sq_left hcop hmul,
   nat_coprime_mul_eq_sq_left hcop.symm (by rw [mul_comm, hmul])⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_13914.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hxyz hgcd
    have hcop_xy : Nat.Coprime x.natAbs y.natAbs := by
      have hg : Nat.gcd x.natAbs y.natAbs = 1 := by
        set g := Nat.gcd x.natAbs y.natAbs
        have hgx : (g : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
        have hgy : (g : ℤ) ∣ y := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
        have hgz2 : (g : ℤ) ^ 2 ∣ z ^ 2 := by
          rw [← hxyz, sq]
          exact mul_dvd_mul hgx hgy
        have hgz_nat : g ^ 2 ∣ z.natAbs ^ 2 := by
          have : ((g ^ 2 : ℕ) : ℤ) ∣ ((z.natAbs ^ 2 : ℕ) : ℤ) := by
            simpa [Int.natAbs_sq] using hgz2
          exact Int.natCast_dvd_natCast.mp this
        have hgz_n : g ∣ z.natAbs := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hgz_nat
        have hgz : (g : ℤ) ∣ z := Int.natCast_dvd.mpr hgz_n
        have hu : IsUnit (g : ℤ) := hgcd g hgx hgy hgz
        have hgn : g = 1 := by
          rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega
        exact hgn
      exact hg
    have hnat_mul : x.natAbs * y.natAbs = z.natAbs ^ 2 := by
      have h1 : (x * y).natAbs = (z ^ 2).natAbs := congrArg Int.natAbs hxyz
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
    obtain ⟨⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩⟩ := nat_coprime_mul_eq_sq hcop_xy hnat_mul
    have hcop_uv : Nat.Coprime u₀ v₀ := by
      rw [hu₀, hv₀] at hcop_xy
      exact (Nat.coprime_pow_left_iff (by norm_num) _ _).mp
        ((Nat.coprime_pow_right_iff (by norm_num) _ _).mp hcop_xy)
    have hzabs : z.natAbs = u₀ * v₀ := by
      have hsq : z.natAbs ^ 2 = (u₀ * v₀) ^ 2 := by
        rw [← hnat_mul, hu₀, hv₀, mul_pow]
      exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
    have hsign_xy : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) := by
      have hnn : 0 ≤ x * y := by rw [hxyz]; exact sq_nonneg z
      rcases le_or_gt 0 x with hx | hx
      · rcases eq_or_lt_of_le hx with rfl | hx'
        · rcases le_or_gt 0 y with hy | hy
          · left; exact ⟨le_rfl, hy⟩
          · right; exact ⟨le_rfl, le_of_lt hy⟩
        · left; exact ⟨hx, nonneg_of_mul_nonneg_right hnn hx'⟩
      · right; exact ⟨le_of_lt hx, nonpos_of_mul_nonneg_right hnn hx⟩
    have hε : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ x = ε * (u₀ : ℤ) ^ 2 ∧ y = ε * (v₀ : ℤ) ^ 2 := by
      rcases hsign_xy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · refine ⟨1, Or.inl rfl, ?_, ?_⟩
        · have hx' : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx
          rw [hu₀] at hx'; push_cast at hx'; linarith
        · have hy' : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy
          rw [hv₀] at hy'; push_cast at hy'; linarith
      · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
        · have hx' : (x.natAbs : ℤ) = -x := Int.ofNat_natAbs_of_nonpos hx
          rw [hu₀] at hx'; push_cast at hx'; linarith
        · have hy' : (y.natAbs : ℤ) = -y := Int.ofNat_natAbs_of_nonpos hy
          rw [hv₀] at hy'; push_cast at hy'; linarith
    rcases hε with ⟨ε, hε1, hx_eq, hy_eq⟩
    have hz_cases : z = (u₀ : ℤ) * (v₀ : ℤ) ∨ z = -(u₀ : ℤ) * (v₀ : ℤ) := by
      have hsq : z ^ 2 = ((u₀ : ℤ) * (v₀ : ℤ)) ^ 2 := by
        rw [← Int.natAbs_sq z, hzabs]; push_cast; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · left; exact h
      · right; linarith
    rcases hz_cases with hz1 | hz2
    · refine ⟨ε, (u₀ : ℤ), (v₀ : ℤ), hε1, Nat.isCoprime_iff_coprime.mpr hcop_uv, hx_eq, hy_eq, hz1⟩
    · refine ⟨ε, -(u₀ : ℤ), (v₀ : ℤ), hε1, (Nat.isCoprime_iff_coprime.mpr hcop_uv).neg_left, ?_, hy_eq, hz2⟩
      rw [neg_sq]; exact hx_eq
  · intro ε u v hε hcop
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    refine ⟨by linear_combination u ^ 2 * v ^ 2 * hε2, ?_⟩
    intro d hdx hdy _
    have hεu : IsUnit ε := by rcases hε with rfl | rfl <;> simp
    have hdu : d ∣ u ^ 2 := (hεu.dvd_mul_left).mp hdx
    have hdv : d ∣ v ^ 2 := (hεu.dvd_mul_left).mp hdy
    have hcop2 : IsCoprime (u ^ 2) (v ^ 2) := (hcop.pow_left).pow_right
    rcases hcop2 with ⟨a, b, hab⟩
    rcases hdu with ⟨k, hk⟩
    rcases hdv with ⟨l, hl⟩
    refine isUnit_of_dvd_one ⟨a * k + b * l, ?_⟩
    linear_combination -hab + a * hk + b * hl
  · intro ε u v ε' u' v' hε hε' hcop hcop' hxu hyv huv
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hε'2 : ε' ^ 2 = 1 := by rcases hε' with rfl | rfl <;> norm_num
    have hε_eq : ε = ε' := by
      by_contra hne
      have hopp : ε' = -ε := by rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp_all
      rw [hopp] at hxu hyv
      have h1 : ε * (u ^ 2 + u' ^ 2) = 0 := by linarith
      have h2 : ε * (v ^ 2 + v' ^ 2) = 0 := by linarith
      have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      have hu0 : u ^ 2 + u' ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left hε_ne
      have hv0 : v ^ 2 + v' ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_left hε_ne
      have hu_z : u = 0 := by nlinarith
      have hv_z : v = 0 := by nlinarith
      rw [hu_z, hv_z] at hcop
      rcases hcop with ⟨a, b, hab⟩
      simp at hab
    subst hε_eq
    have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hu2 : u ^ 2 = u' ^ 2 := mul_left_cancel₀ hε_ne hxu
    have hv2 : v ^ 2 = v' ^ 2 := mul_left_cancel₀ hε_ne hyv
    refine ⟨rfl, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu2 with hu | hu <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv2 with hv | hv
    · left; exact ⟨hu.symm, hv.symm⟩
    · by_cases h0 : u = 0
      · right; subst h0; exact ⟨by linarith, by linarith⟩
      · by_cases hv0 : v = 0
        · left; subst hv0; exact ⟨hu.symm, by linarith⟩
        · exfalso
          rw [hu, hv] at huv
          have : 2 * (u' * v') = 0 := by linarith
          have : u' * v' = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h <;> simp_all
    · by_cases h0 : u = 0
      · left; subst h0; exact ⟨by linarith, hv.symm⟩
      · by_cases hv0 : v = 0
        · right; subst hv0; exact ⟨by linarith, by linarith⟩
        · exfalso
          rw [hu, hv] at huv
          have : 2 * (u' * v') = 0 := by linarith
          have : u' * v' = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h <;> simp_all
    · right; exact ⟨by linarith, by linarith⟩
