import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1
import Mathlib

/-!
Proof of BealConjecture.beal_conjecture.R2.H1.R1.H2.R1.H1:
Unconditional parity, mod-8, quadratic-reciprocity (p % 4 = 1), Fermat (4,4,2),
and elementary Gaussian-integer (4,4,3) obstructions for a ^ x + b ^ y = p ^ k
with gcd(x, y) = 2 ^ t.
-/

namespace BealR2H1R1H2R1H1

lemma exists_pow_of_mul_eq_pow_nat {x y m n : ℕ} (hcop : x.Coprime y)
    (hmul : x * y = m ^ n) : ∃ u v : ℕ, x = u ^ n ∧ y = v ^ n := by
  have h1 : IsUnit (gcd x y) := by
    have : gcd x y = 1 := hcop
    rw [this]; exact isUnit_one
  obtain ⟨u, hu⟩ := exists_associated_pow_of_mul_eq_pow h1 hmul
  have h2 : IsUnit (gcd y x) := by
    have : gcd y x = 1 := hcop.symm
    rw [this]; exact isUnit_one
  obtain ⟨v, hv⟩ := exists_associated_pow_of_mul_eq_pow h2 (mul_comm x y ▸ hmul)
  exact ⟨u, v, (associated_iff_eq.mp hu).symm, (associated_iff_eq.mp hv).symm⟩

lemma exists_sq_of_mul_eq_sq_pos {x y z : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hcop : Int.gcd x y = 1) (hmul : x * y = z ^ 2) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ x = a ^ 2 ∧ y = b ^ 2 := by
  have hnat : x.natAbs * y.natAbs = z.natAbs ^ 2 := by
    have := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  obtain ⟨a, b, ha, hb⟩ := exists_pow_of_mul_eq_pow_nat hcop hnat
  have ha_pos : 0 < a := by
    by_contra h; push Not at h
    have ha0 : a = 0 := by omega
    rw [ha0] at ha; simp at ha; omega
  have hb_pos : 0 < b := by
    by_contra h; push Not at h
    have hb0 : b = 0 := by omega
    rw [hb0] at hb; simp at hb; omega
  refine ⟨(a : ℤ), (b : ℤ), by omega, by omega, ?_, ?_⟩
  · have hx1 : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx.le
    rw [← hx1, ha]; push_cast; rfl
  · have hy1 : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy.le
    rw [← hy1, hb]; push_cast; rfl

lemma exists_fourth_of_mul_eq_fourth_pos {x y z : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hcop : Int.gcd x y = 1) (hmul : x * y = z ^ 4) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ x = a ^ 4 ∧ y = b ^ 4 := by
  have hnat : x.natAbs * y.natAbs = z.natAbs ^ 4 := by
    have := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  obtain ⟨a, b, ha, hb⟩ := exists_pow_of_mul_eq_pow_nat hcop hnat
  have ha_pos : 0 < a := by
    by_contra h; push Not at h
    have ha0 : a = 0 := by omega
    rw [ha0] at ha; simp at ha; omega
  have hb_pos : 0 < b := by
    by_contra h; push Not at h
    have hb0 : b = 0 := by omega
    rw [hb0] at hb; simp at hb; omega
  refine ⟨(a : ℤ), (b : ℤ), by omega, by omega, ?_, ?_⟩
  · have hx1 : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx.le
    rw [← hx1, ha]; push_cast; rfl
  · have hy1 : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy.le
    rw [← hy1, hb]; push_cast; rfl

lemma not_fermat_42_sub :
    ∀ n : ℕ, ∀ x y z : ℤ, x.natAbs = n → 0 < x → 0 < y → 0 < z →
      Int.gcd x y = 1 → x % 2 = 1 → y % 2 = 0 → x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y z hxn hx hy hz hxy hx2 hy2 heq
    have hz2 : z % 2 = 1 := by
      have h1 : (z ^ 2) % 2 = (x ^ 4 - y ^ 4) % 2 := by rw [heq]
      have h2 : (x ^ 4 - y ^ 4) % 2 = 1 := by
        have hx4 : x ^ 4 % 2 = 1 := by
          rw [show x ^ 4 = x * x * x * x by ring]
          simp [Int.mul_emod, hx2]
        have hy4 : y ^ 4 % 2 = 0 := by
          rw [show y ^ 4 = y * y * y * y by ring]
          simp [Int.mul_emod, hy2]
        omega
      rcases Int.emod_two_eq_zero_or_one z with h0 | h1'
      · exfalso
        have : z ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, h0]; norm_num
        omega
      · exact h1'
    have hcop_zy2 : Int.gcd z (y ^ 2) = 1 := by
      apply Int.isCoprime_iff_gcd_eq_one.mp
      apply IsCoprime.of_mul_left_left (x := z)
      rw [← sq, ← heq]
      have hcop_x4y4 : IsCoprime (x ^ 4) (y ^ 4) :=
        (Int.isCoprime_iff_gcd_eq_one.mpr hxy).pow
      have hcop_x4y2 : IsCoprime (x ^ 4) (y ^ 2) :=
        ((Int.isCoprime_iff_gcd_eq_one.mpr hxy).pow_left).pow_right
      rw [show x ^ 4 - y ^ 4 = x ^ 4 + (-y ^ 2) * y ^ 2 by ring]
      exact hcop_x4y2.add_mul_right_left (-y ^ 2)
    have hpt1 : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
      delta PythagoreanTriple; linear_combination -heq
    obtain ⟨r, s, hr1, hr2, hr3, hcop_rs, hpar_rs, hr0⟩ :=
      hpt1.coprime_classification' hcop_zy2 hz2 (by positivity)
    have hr_pos : 0 < r := by
      by_contra h
      have h0 : r = 0 := by omega
      rw [h0] at hr2; nlinarith
    have hs_pos : 0 < s := by nlinarith
    have hstep : ∀ {p q : ℤ}, 0 < p → 0 < q → Int.gcd p q = 1 →
        p % 2 = 1 → q % 2 = 0 → 2 * p * q = y ^ 2 → p ^ 2 + q ^ 2 = x ^ 2 → False := by
      intro p q hp hq hpq hp2 hq2 hpq_y hpq_x
      obtain ⟨q', rfl⟩ := Int.dvd_of_emod_eq_zero hq2
      obtain ⟨y', rfl⟩ := Int.dvd_of_emod_eq_zero hy2
      have hmul' : p * q' = y' ^ 2 := by linarith
      have hcop_pq' : Int.gcd p q' = 1 := by
        apply Int.isCoprime_iff_gcd_eq_one.mp
        exact (Int.isCoprime_iff_gcd_eq_one.mpr hpq).of_mul_right_right
      obtain ⟨a, b, ha, hb, rfl, rfl⟩ :=
        exists_sq_of_mul_eq_sq_pos hp (by omega) hcop_pq' hmul'
      have ha2 : a % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one a with h0 | h1
        · exfalso
          have : a ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, h0]; norm_num
          omega
        · exact h1
      have hcop_a2 : Int.gcd (a ^ 2) (2 * b ^ 2) = 1 := by
        apply Int.isCoprime_iff_gcd_eq_one.mp
        have h1 : IsCoprime (a ^ 2) (2 : ℤ) := by
          refine ⟨1, -(a ^ 2 / 2), ?_⟩
          omega
        exact h1.mul_right (Int.isCoprime_iff_gcd_eq_one.mpr hcop_pq')
      have hpt2 : PythagoreanTriple (a ^ 2) (2 * b ^ 2) x := by
        delta PythagoreanTriple; linear_combination hpq_x
      obtain ⟨c, d, hc1, hc2, hc3, hcop_cd, hpar_cd, hc0⟩ :=
        hpt2.coprime_classification' hcop_a2 hp2 hx
      have hcd : c * d = b ^ 2 := by linarith
      have hc_pos : 0 < c := by
        by_contra h
        have h0 : c = 0 := by omega
        rw [h0] at hcd; nlinarith
      have hd_pos : 0 < d := pos_of_mul_pos_right (by rw [hcd]; positivity) hc_pos.le
      obtain ⟨e, f, he, hf, rfl, rfl⟩ :=
        exists_sq_of_mul_eq_sq_pos hc_pos hd_pos hcop_cd hcd
      have hcop_ef : Int.gcd e f = 1 := by
        apply Int.isCoprime_iff_gcd_eq_one.mp
        have : IsCoprime (e ^ 2) (f ^ 2) := Int.isCoprime_iff_gcd_eq_one.mpr hcop_cd
        exact (IsCoprime.pow_right_iff (by decide)).mp ((IsCoprime.pow_left_iff (by decide)).mp this)
      have hef_par : e % 2 = 1 ∧ f % 2 = 0 := by
        rcases hpar_cd with ⟨hc_e, hd_o⟩ | ⟨hc_o, hd_e⟩
        · exfalso
          have ha4 : a ^ 2 % 4 = 1 := by
            have : a % 4 = 1 ∨ a % 4 = 3 := by omega
            rcases this with h | h <;> simp [sq, Int.mul_emod, h]
          have he2 : e % 2 = 0 := by
            rcases Int.emod_two_eq_zero_or_one e with h0 | h1
            · exact h0
            · exfalso; have : e ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, h1]; norm_num
              omega
          have hf2 : f % 2 = 1 := by
            rcases Int.emod_two_eq_zero_or_one f with h0 | h1
            · exfalso; have : f ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, h0]; norm_num
              omega
            · exact h1
          have he4 : e ^ 4 % 4 = 0 := by
            obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero he2
            rw [show (2 * k) ^ 4 = 4 * (4 * k ^ 4) by ring]; omega
          have hf4 : f ^ 4 % 4 = 1 := by
            have : f % 4 = 1 ∨ f % 4 = 3 := by omega
            rcases this with h | h <;>
              simp [show f ^ 4 = f * f * f * f by ring, Int.mul_emod, h]
          have hsub : (e ^ 4 - f ^ 4) % 4 = 3 := by omega
          have : e ^ 4 - f ^ 4 = a ^ 2 := by linear_combination -hc1
          omega
        · constructor
          · rcases Int.emod_two_eq_zero_or_one e with h0 | h1
            · exfalso; have : e ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, h0]; norm_num
              omega
            · exact h1
          · rcases Int.emod_two_eq_zero_or_one f with h0 | h1
            · exact h0
            · exfalso; have : f ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, h1]; norm_num
              omega
      have helt : e.natAbs < n := by
        have h1 : e ≤ e ^ 2 := Int.le_self_sq e
        have h2 : e ^ 2 ≤ (e ^ 2) ^ 2 := Int.le_self_sq (e ^ 2)
        have h3 : 0 < (f ^ 2) ^ 2 := by positivity
        have h4 : e < x := by linarith
        omega
      exact ih e.natAbs helt e f a rfl he hf ha hcop_ef hef_par.1 hef_par.2
        (by linear_combination -hc1)
    rcases hpar_rs with ⟨hr_e, hs_o⟩ | ⟨hr_o, hs_e⟩
    · exact hstep hs_pos hr_pos (by rw [Int.gcd_comm]; exact hcop_rs) hs_o hr_e
        (by linear_combination -hr2) (by linear_combination -hr3)
    · exact hstep hr_pos hs_pos hcop_rs hr_o hs_e
        (by linear_combination -hr2) (by linear_combination -hr3)

lemma no_fourth_sub_three_fourth {y z w : ℕ} (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (hyz : y.Coprime z) (hy_odd : y % 2 = 1) (hz_odd : z % 2 = 1) (hw_even : w % 2 = 0)
    (hy3 : ¬ 3 ∣ y) : y ^ 4 ≠ z ^ 4 + 3 * w ^ 4 := by
  intro heq
  have hzy : z < y := by
    by_contra h; push Not at h
    have h4 : y ^ 4 ≤ z ^ 4 := Nat.pow_le_pow_left h 4
    have hw4 : 0 < 3 * w ^ 4 := by positivity
    omega
  obtain ⟨w', rfl⟩ := Nat.dvd_of_mod_eq_zero hw_even
  have hw' : 0 < w' := by omega
  have hfac : (y ^ 2 - z ^ 2) * (y ^ 2 + z ^ 2) = 48 * w' ^ 4 := by
    zify [show z ^ 2 ≤ y ^ 2 from Nat.pow_le_pow_left hzy.le 2]
    have hZ : (y : ℤ) ^ 4 = (z : ℤ) ^ 4 + 3 * (2 * (w' : ℤ)) ^ 4 := by exact_mod_cast heq
    linarith
  have hy2_8 : y ^ 2 % 8 = 1 := by
    have : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [Nat.pow_mod, h] <;> decide
  have hz2_8 : z ^ 2 % 8 = 1 := by
    have : z % 8 = 1 ∨ z % 8 = 3 ∨ z % 8 = 5 ∨ z % 8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [Nat.pow_mod, h] <;> decide
  have hsum2 : 2 ∣ y ^ 2 + z ^ 2 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨A, hA⟩ := hsum2
  have hA_odd : A % 2 = 1 := by omega
  have hA_not3 : ¬ 3 ∣ A := by
    intro h3A
    have h3sum : 3 ∣ y ^ 2 + z ^ 2 := by rw [hA]; exact dvd_mul_of_dvd_right h3A 2
    have hy3m : y ^ 2 % 3 = 1 := by
      have : y % 3 = 1 ∨ y % 3 = 2 := by omega
      rcases this with h | h <;> rw [Nat.pow_mod, h] <;> decide
    have hz3m : z ^ 2 % 3 = 0 ∨ z ^ 2 % 3 = 1 := by
      have : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
      rcases this with h | h | h <;> rw [Nat.pow_mod, h] <;> decide
    omega
  have hdiff8 : 8 ∣ y ^ 2 - z ^ 2 := by
    have hle : z ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hzy.le 2
    omega
  have hdiff3 : 3 ∣ y ^ 2 - z ^ 2 := by
    have h3prod : 3 ∣ (y ^ 2 - z ^ 2) * A := by
      have : (y ^ 2 - z ^ 2) * A = 24 * w' ^ 4 := by
        rw [hA] at hfac; linarith
      rw [this]; exact ⟨8 * w' ^ 4, by ring⟩
    exact (Nat.prime_three.dvd_mul.mp h3prod).resolve_right hA_not3
  have hdiff24 : 24 ∣ y ^ 2 - z ^ 2 :=
    (show Nat.Coprime 8 3 by decide).mul_dvd_of_dvd_of_dvd hdiff8 hdiff3
  obtain ⟨B, hB⟩ := hdiff24
  have hAB_mul : A * B = w' ^ 4 := by
    rw [hA, hB] at hfac; linarith
  have hAB_cop : A.Coprime B := by
    apply Nat.coprime_of_dvd
    intro l hl hlA hlB
    have hl2 : l ≠ 2 := by intro h2; subst h2; omega
    have hl_sum : l ∣ y ^ 2 + z ^ 2 := by rw [hA]; exact dvd_mul_of_dvd_right hlA 2
    have hl_diff : l ∣ y ^ 2 - z ^ 2 := by rw [hB]; exact dvd_mul_of_dvd_right hlB 24
    have hle : z ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hzy.le 2
    have h2y2 : l ∣ 2 * y ^ 2 := by
      have : 2 * y ^ 2 = (y ^ 2 + z ^ 2) + (y ^ 2 - z ^ 2) := by omega
      rw [this]; exact dvd_add hl_sum hl_diff
    have h2z2 : l ∣ 2 * z ^ 2 := by
      have : 2 * z ^ 2 = (y ^ 2 + z ^ 2) - (y ^ 2 - z ^ 2) := by omega
      rw [this]; exact Nat.dvd_sub hl_sum hl_diff
    have hly : l ∣ y := hl.dvd_of_dvd_pow
      ((hl.dvd_mul.mp h2y2).resolve_left (fun h => hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h)))
    have hlz : l ∣ z := hl.dvd_of_dvd_pow
      ((hl.dvd_mul.mp h2z2).resolve_left (fun h => hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h)))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hly, hlz⟩) hyz
  obtain ⟨p, q, hpA, hqB⟩ := exists_pow_of_mul_eq_pow_nat hAB_cop hAB_mul
  have hp_pos : 0 < p := by
    by_contra h; push Not at h
    have hp0 : p = 0 := by omega
    rw [hp0] at hpA; simp at hpA; omega
  have hq_pos : 0 < q := by
    by_contra h; push Not at h
    have hq0 : q = 0 := by omega
    rw [hq0] at hqB; simp at hqB
    rw [hqB, mul_zero] at hB
    have : z ^ 2 < y ^ 2 := Nat.pow_lt_pow_left hzy (by decide)
    omega
  obtain ⟨d1, hd1⟩ : ∃ d1 : ℕ, y - z = 2 * d1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨d2, hd2⟩ : ∃ d2 : ℕ, y + z = 2 * d2 := Nat.dvd_of_mod_eq_zero (by omega)
  have hd1_pos : 0 < d1 := by omega
  have hd2_pos : 0 < d2 := by omega
  have hd_mul : d1 * d2 = 6 * q ^ 4 := by
    have hprod : (y - z) * (y + z) = 24 * q ^ 4 := by
      rw [← hqB, ← hB]
      zify [hzy.le, show z ^ 2 ≤ y ^ 2 from Nat.pow_le_pow_left hzy.le 2]; ring
    rw [hd1, hd2] at hprod; linarith
  have hd_sum : d1 + d2 = y := by omega
  have hd_sq : d1 ^ 2 + d2 ^ 2 = p ^ 4 := by
    have h1 : (y - z) ^ 2 + (y + z) ^ 2 = 2 * (y ^ 2 + z ^ 2) := by
      zify [hzy.le]; ring
    rw [hd1, hd2, hA, hpA] at h1; linarith
  have hd_cop : d1.Coprime d2 := by
    apply Nat.coprime_of_dvd
    intro l hl hl1 hl2
    have hly : l ∣ y := by rw [← hd_sum]; exact dvd_add hl1 hl2
    have hlz : l ∣ z := by
      have : z = d2 - d1 := by omega
      rw [this]; exact Nat.dvd_sub hl2 hl1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hly, hlz⟩) hyz
  have hcase : ∀ {a b : ℕ}, 0 < a → 0 < b → a.Coprime b →
      a * b = 6 * q ^ 4 → a ^ 2 + b ^ 2 = p ^ 4 → a % 2 = 1 → b % 2 = 0 → False := by
    intro a b ha_p hb_p hab hab_mul hab_sq ha_odd hb_even
    have hb2 : 2 ∣ b := Nat.dvd_of_mod_eq_zero hb_even
    have ha3_or : 3 ∣ a ∨ 3 ∣ b := by
      have h3ab : 3 ∣ a * b := ⟨2 * q ^ 4, by linarith⟩
      exact Nat.prime_three.dvd_mul.mp h3ab
    rcases ha3_or with ha3 | hb3
    · obtain ⟨a', rfl⟩ := ha3
      obtain ⟨b', rfl⟩ := hb2
      have hmul' : a' * b' = q ^ 4 := by linarith
      have hcop' : a'.Coprime b' :=
        (hab.coprime_mul_left_right).symm.coprime_mul_left_right.symm
      obtain ⟨u, v, rfl, rfl⟩ := exists_pow_of_mul_eq_pow_nat hcop' hmul'
      have hu_pos : 0 < u := by
        by_contra h; push Not at h
        have : u = 0 := by omega
        rw [this] at ha_p; simp at ha_p
      have hv_pos : 0 < v := by
        by_contra h; push Not at h
        have : v = 0 := by omega
        rw [this] at hb_p; simp at hb_p
      have hpt : PythagoreanTriple (3 * (u : ℤ) ^ 4) (2 * (v : ℤ) ^ 4) ((p : ℤ) ^ 2) := by
        delta PythagoreanTriple
        have hZ : (3 * (u : ℤ) ^ 4) ^ 2 + (2 * (v : ℤ) ^ 4) ^ 2 = (p : ℤ) ^ 4 := by
          exact_mod_cast hab_sq
        linear_combination hZ
      have hcop_pt : Int.gcd (3 * (u : ℤ) ^ 4) (2 * (v : ℤ) ^ 4) = 1 := by
        exact_mod_cast hab
      have hodd_pt : (3 * (u : ℤ) ^ 4) % 2 = 1 := by
        have h1 : ((3 * u ^ 4 : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast ha_odd
        simpa using h1
      obtain ⟨m, n, hm1, hm2, hm3, hcop_mn, _, hm0⟩ :=
        hpt.coprime_classification' hcop_pt hodd_pt (by positivity)
      have hmn : m * n = (v : ℤ) ^ 4 := by linarith
      have hm_pos : 0 < m := by
        by_contra h
        have h0 : m = 0 := by omega
        rw [h0, zero_mul] at hmn
        have : (0 : ℤ) < (v : ℤ) ^ 4 := by positivity
        linarith
      have hn_pos : 0 < n := pos_of_mul_pos_right (by rw [hmn]; positivity) hm_pos.le
      obtain ⟨r, s, hr, hs, rfl, rfl⟩ :=
        exists_fourth_of_mul_eq_fourth_pos hm_pos hn_pos hcop_mn hmn
      exact not_fermat_42 (a := r ^ 2) (b := s ^ 2) (c := (p : ℤ))
        (by positivity) (by positivity) (by linear_combination -hm3)
    · have hb6 : 6 ∣ b := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd hb2 hb3
      obtain ⟨b', rfl⟩ := hb6
      have hmul' : a * b' = q ^ 4 := by linarith
      have hcop' : a.Coprime b' := hab.coprime_mul_left_right
      obtain ⟨u, v, rfl, rfl⟩ := exists_pow_of_mul_eq_pow_nat hcop' hmul'
      have hu_pos : 0 < u := by
        by_contra h; push Not at h
        have : u = 0 := by omega
        rw [this] at ha_p; simp at ha_p
      have hv_pos : 0 < v := by
        by_contra h; push Not at h
        have : v = 0 := by omega
        rw [this] at hb_p; simp at hb_p
      have hpt : PythagoreanTriple ((u : ℤ) ^ 4) (6 * (v : ℤ) ^ 4) ((p : ℤ) ^ 2) := by
        delta PythagoreanTriple
        have hZ : ((u : ℤ) ^ 4) ^ 2 + (6 * (v : ℤ) ^ 4) ^ 2 = (p : ℤ) ^ 4 := by
          exact_mod_cast hab_sq
        linear_combination hZ
      have hcop_pt : Int.gcd ((u : ℤ) ^ 4) (6 * (v : ℤ) ^ 4) = 1 := by
        exact_mod_cast hab
      have hodd_pt : ((u : ℤ) ^ 4) % 2 = 1 := by
        have h1 : ((u ^ 4 : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast ha_odd
        simpa using h1
      obtain ⟨m, n, hm1, hm2, hm3, hcop_mn, hpar_mn, hm0⟩ :=
        hpt.coprime_classification' hcop_pt hodd_pt (by positivity)
      have hm_pos : 0 < m := by
        by_contra h
        have h0 : m = 0 := by omega
        rw [h0] at hm2
        have : (0 : ℤ) < 6 * (v : ℤ) ^ 4 := by positivity
        linarith
      have hn_pos : 0 < n := pos_of_mul_pos_right (by
        have : (0 : ℤ) < 6 * (v : ℤ) ^ 4 := by positivity
        linarith : 0 < m * n) hm_pos.le
      have hmn_par : m % 2 = 1 ∧ n % 2 = 0 := by
        rcases hpar_mn with ⟨hm_e, hn_o⟩ | ⟨hm_o, hn_e⟩
        · exfalso
          have hu4 : (u : ℤ) ^ 4 % 4 = 1 := by
            have hu_odd : (u : ℤ) % 2 = 1 := by
              rcases Int.emod_two_eq_zero_or_one (u : ℤ) with h0 | h1
              · exfalso
                have : (u : ℤ) ^ 4 % 2 = 0 := by
                  rw [show (u : ℤ) ^ 4 = u * u * u * u by ring]; simp [Int.mul_emod, h0]
                omega
              · exact h1
            have : (u : ℤ) % 4 = 1 ∨ (u : ℤ) % 4 = 3 := by omega
            rcases this with h | h <;>
              simp [show (u : ℤ) ^ 4 = u * u * u * u by ring, Int.mul_emod, h]
          have hm4 : m ^ 2 % 4 = 0 := by
            obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hm_e
            rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]; omega
          have hn4 : n ^ 2 % 4 = 1 := by
            have : n % 4 = 1 ∨ n % 4 = 3 := by omega
            rcases this with h | h <;> simp [sq, Int.mul_emod, h]
          omega
        · exact ⟨hm_o, hn_e⟩
      exact not_fermat_42_sub m.natAbs m n ((u : ℤ) ^ 2 * (p : ℤ)) rfl hm_pos hn_pos
        (by positivity) hcop_mn hmn_par.1 hmn_par.2
        (by
          have h1 : m ^ 4 - n ^ 4 = (m ^ 2 - n ^ 2) * (m ^ 2 + n ^ 2) := by ring
          rw [h1, ← hm1, ← hm3]; ring)
  rcases Nat.mod_two_eq_zero_or_one d1 with hd1e | hd1o
  · exact hcase hd2_pos hd1_pos hd_cop.symm (by linarith) (by linarith) (by omega) hd1e
  · exact hcase hd1_pos hd2_pos hd_cop hd_mul hd_sq hd1o (by omega)

lemma no_ramified_cube_system {s t A B : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hA : 0 < A) (hB : 0 < B) (hst : s.Coprime t) (hs_even : s % 2 = 0) (ht_odd : t % 2 = 1)
    (ht3 : ¬ 3 ∣ t) (heq1 : t ^ 4 = A ^ 2 + 3 * s ^ 4) (heq2 : t ^ 4 = B ^ 2 + 27 * s ^ 4) :
    False := by
  have hBA : B < A := by
    have hlt : B ^ 2 < A ^ 2 := by
      have hs4 : 0 < s ^ 4 := by positivity
      omega
    by_contra h; push Not at h
    have := Nat.pow_le_pow_left h 2
    omega
  have hA_odd : A % 2 = 1 := by
    have ht4 : t ^ 4 % 2 = 1 := by rw [Nat.pow_mod, ht_odd]
    have hs4 : s ^ 4 % 2 = 0 := by rw [Nat.pow_mod, hs_even]
    rcases Nat.mod_two_eq_zero_or_one A with h0 | h1
    · exfalso; have : A ^ 2 % 2 = 0 := by rw [Nat.pow_mod, h0]
      omega
    · exact h1
  have hB_odd : B % 2 = 1 := by
    have ht4 : t ^ 4 % 2 = 1 := by rw [Nat.pow_mod, ht_odd]
    have hs4 : s ^ 4 % 2 = 0 := by rw [Nat.pow_mod, hs_even]
    rcases Nat.mod_two_eq_zero_or_one B with h0 | h1
    · exfalso; have : B ^ 2 % 2 = 0 := by rw [Nat.pow_mod, h0]
      omega
    · exact h1
  have hAB_cop : A.Coprime B := by
    apply Nat.coprime_of_dvd
    intro l hl hlA hlB
    have hl2 : l ≠ 2 := by intro h2; subst h2; omega
    have hl3 : l ≠ 3 := by
      intro h3; subst h3
      have h3t4 : 3 ∣ t ^ 4 := by
        rw [heq1]; exact dvd_add (dvd_pow hlA (by decide)) (dvd_mul_of_dvd_left dvd_rfl _)
      exact ht3 (Nat.prime_three.dvd_of_dvd_pow h3t4)
    have h24s4 : l ∣ 24 * s ^ 4 := by
      have : 24 * s ^ 4 = A ^ 2 - B ^ 2 := by omega
      rw [this]; exact Nat.dvd_sub (dvd_pow hlA (by decide)) (dvd_pow hlB (by decide))
    have h8t4 : l ∣ 8 * t ^ 4 := by
      have : 8 * t ^ 4 = 9 * A ^ 2 - B ^ 2 := by omega
      rw [this]; exact Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_pow hlA (by decide)) 9)
        (dvd_pow hlB (by decide))
    have hcop24 : l.Coprime 24 := by
      apply Nat.coprime_of_dvd
      intro q hq hql hq24
      have hqe : q = l := (Nat.prime_dvd_prime_iff_eq hq hl).mp hql
      subst hqe
      have hqle : q ≤ 24 := Nat.le_of_dvd (by decide) hq24
      interval_cases q <;> first | exact absurd hq (by decide) | exact hl2 rfl | exact hl3 rfl | exact absurd hq24 (by decide)
    have hcop8 : l.Coprime 8 := by
      apply Nat.coprime_of_dvd
      intro q hq hql hq8
      have hqe : q = l := (Nat.prime_dvd_prime_iff_eq hq hl).mp hql
      subst hqe
      have hqle : q ≤ 8 := Nat.le_of_dvd (by decide) hq8
      interval_cases q <;> first | exact absurd hq (by decide) | exact hl2 rfl | exact absurd hq8 (by decide)
    have hls : l ∣ s := hl.dvd_of_dvd_pow (hcop24.dvd_of_dvd_mul_left h24s4)
    have hlt : l ∣ t := hl.dvd_of_dvd_pow (hcop8.dvd_of_dvd_mul_left h8t4)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hls, hlt⟩) hst
  obtain ⟨u1, hu1⟩ : ∃ u1 : ℕ, 3 * A - B = 2 * u1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨u2, hu2⟩ : ∃ u2 : ℕ, 3 * A + B = 2 * u2 := Nat.dvd_of_mod_eq_zero (by omega)
  have hu1_pos : 0 < u1 := by omega
  have hu2_pos : 0 < u2 := by omega
  have hu_mul : u1 * u2 = 2 * t ^ 4 := by
    have h1 : (3 * A - B) * (3 * A + B) = 8 * t ^ 4 := by
      zify [show B ≤ 3 * A by omega]
      have h1' : (t : ℤ) ^ 4 = (A : ℤ) ^ 2 + 3 * (s : ℤ) ^ 4 := by exact_mod_cast heq1
      have h2' : (t : ℤ) ^ 4 = (B : ℤ) ^ 2 + 27 * (s : ℤ) ^ 4 := by exact_mod_cast heq2
      linarith
    rw [hu1, hu2] at h1; linarith
  have hu_cop : u1.Coprime u2 := by
    apply Nat.coprime_of_dvd
    intro l hl hl1 hl2
    have h3A : l ∣ 3 * A := by
      have : 3 * A = u1 + u2 := by omega
      rw [this]; exact dvd_add hl1 hl2
    have hB' : l ∣ B := by
      have : B = u2 - u1 := by omega
      rw [this]; exact Nat.dvd_sub hl2 hl1
    have hl3 : l ≠ 3 := by
      intro h3; subst h3
      have h3t4 : 3 ∣ t ^ 4 := by
        rw [heq2]; exact dvd_add (dvd_pow hB' (by decide)) (dvd_mul_of_dvd_left (by decide) _)
      exact ht3 (Nat.prime_three.dvd_of_dvd_pow h3t4)
    have hA' : l ∣ A := (hl.dvd_mul.mp h3A).resolve_left
      (fun h => hl3 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp h))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hA', hB'⟩) hAB_cop
  have hxy_ex : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ x % 2 = 1 ∧ y % 2 = 1 ∧
      ¬ 3 ∣ x ∧ ¬ 3 ∣ y ∧ 3 * A = x ^ 4 + 2 * y ^ 4 ∧
      ((B : ℤ) = (x : ℤ) ^ 4 - 2 * (y : ℤ) ^ 4 ∨ (B : ℤ) = 2 * (y : ℤ) ^ 4 - (x : ℤ) ^ 4) := by
    have hstep : ∀ {p q : ℕ}, 0 < p → 0 < q → p.Coprime q → p * q = 2 * t ^ 4 →
        p % 2 = 1 → q % 2 = 0 →
        ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ x % 2 = 1 ∧ y % 2 = 1 ∧
          ¬ 3 ∣ x ∧ ¬ 3 ∣ y ∧ p = x ^ 4 ∧ q = 2 * y ^ 4 := by
      intro p q hp hq hpq hmul hp_odd hq_even
      obtain ⟨q', rfl⟩ := Nat.dvd_of_mod_eq_zero hq_even
      have hmul' : p * q' = t ^ 4 := by linarith
      have hcop' : p.Coprime q' := hpq.coprime_mul_left_right
      obtain ⟨x, y, rfl, rfl⟩ := exists_pow_of_mul_eq_pow_nat hcop' hmul'
      have hx_pos : 0 < x := by
        by_contra h; push Not at h
        have : x = 0 := by omega
        rw [this] at hp; simp at hp
      have hy_pos : 0 < y := by
        by_contra h; push Not at h
        have : y = 0 := by omega
        rw [this] at hq; simp at hq
      have hxy_cop : x.Coprime y :=
        (Nat.coprime_pow_right_iff (by decide) x y).mp
          ((Nat.coprime_pow_left_iff (by decide) x (y ^ 4)).mp hcop')
      have hxy_t : x * y = t := by
        have h1 : (x * y) ^ 4 = t ^ 4 := by rw [mul_pow]; exact hmul'
        exact Nat.pow_left_injective (by decide : 4 ≠ 0) h1
      have hx_odd : x % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
        · exfalso; have : t % 2 = 0 := by rw [← hxy_t, Nat.mul_mod, h0]; simp
          omega
        · exact h1
      have hy_odd : y % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
        · exfalso; have : t % 2 = 0 := by rw [← hxy_t, Nat.mul_mod, h0]; simp
          omega
        · exact h1
      have hx3 : ¬ 3 ∣ x := fun h => ht3 (by rw [← hxy_t]; exact dvd_mul_of_dvd_left h y)
      have hy3 : ¬ 3 ∣ y := fun h => ht3 (by rw [← hxy_t]; exact dvd_mul_of_dvd_right h x)
      exact ⟨x, y, hx_pos, hy_pos, hxy_cop, hx_odd, hy_odd, hx3, hy3, rfl, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one u1 with h1e | h1o
    · have h2o : u2 % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one u2 with h2e | h2o
        · exfalso
          exact (Nat.Prime.not_coprime_iff_dvd.mpr
            ⟨2, Nat.prime_two, Nat.dvd_of_mod_eq_zero h1e, Nat.dvd_of_mod_eq_zero h2e⟩) hu_cop
        · exact h2o
      obtain ⟨x, y, hx, hy, hcop, hxo, hyo, hx3, hy3, hu2eq, hu1eq⟩ :=
        hstep hu2_pos hu1_pos hu_cop.symm (by linarith) h2o h1e
      refine ⟨x, y, hx, hy, hcop, hxo, hyo, hx3, hy3, by omega, Or.inl ?_⟩
      have h1 : B + u1 = u2 := by omega
      have hZ : (B : ℤ) + (u1 : ℤ) = (u2 : ℤ) := by exact_mod_cast h1
      have hu1Z : (u1 : ℤ) = 2 * (y : ℤ) ^ 4 := by exact_mod_cast hu1eq
      have hu2Z : (u2 : ℤ) = (x : ℤ) ^ 4 := by exact_mod_cast hu2eq
      linarith
    · have h2e : u2 % 2 = 0 := by
        have h1 : (u1 * u2) % 2 = 0 := by rw [hu_mul]; omega
        rw [Nat.mul_mod, h1o] at h1; omega
      obtain ⟨x, y, hx, hy, hcop, hxo, hyo, hx3, hy3, hu1eq, hu2eq⟩ :=
        hstep hu1_pos hu2_pos hu_cop hu_mul h1o h2e
      refine ⟨x, y, hx, hy, hcop, hxo, hyo, hx3, hy3, by omega, Or.inr ?_⟩
      have h1 : B + u1 = u2 := by omega
      have hZ : (B : ℤ) + (u1 : ℤ) = (u2 : ℤ) := by exact_mod_cast h1
      have hu1Z : (u1 : ℤ) = (x : ℤ) ^ 4 := by exact_mod_cast hu1eq
      have hu2Z : (u2 : ℤ) = 2 * (y : ℤ) ^ 4 := by exact_mod_cast hu2eq
      linarith
  obtain ⟨x, y, hx, hy, hxy_cop, hx_odd, hy_odd, hx3, hy3, h3A, hB_eq⟩ := hxy_ex
  have hprod_Z : ((x : ℤ) ^ 4 - (y : ℤ) ^ 4) * (4 * (y : ℤ) ^ 4 - (x : ℤ) ^ 4) = 27 * (s : ℤ) ^ 4 := by
    have hAB_diff : 9 * ((A : ℤ) ^ 2 - (B : ℤ) ^ 2) = 216 * (s : ℤ) ^ 4 := by
      have h1' : (t : ℤ) ^ 4 = (A : ℤ) ^ 2 + 3 * (s : ℤ) ^ 4 := by exact_mod_cast heq1
      have h2' : (t : ℤ) ^ 4 = (B : ℤ) ^ 2 + 27 * (s : ℤ) ^ 4 := by exact_mod_cast heq2
      linarith
    have h3AZ : 3 * (A : ℤ) = (x : ℤ) ^ 4 + 2 * (y : ℤ) ^ 4 := by exact_mod_cast h3A
    have h8 : 8 * (((x : ℤ) ^ 4 - (y : ℤ) ^ 4) * (4 * (y : ℤ) ^ 4 - (x : ℤ) ^ 4)) =
        8 * (27 * (s : ℤ) ^ 4) := by
      rcases hB_eq with hBe | hBe
      · linear_combination hAB_diff - (3 * (A : ℤ) + (x : ℤ) ^ 4 + 2 * (y : ℤ) ^ 4) * h3AZ
          + 9 * ((B : ℤ) + (x : ℤ) ^ 4 - 2 * (y : ℤ) ^ 4) * hBe
      · linear_combination hAB_diff - (3 * (A : ℤ) + (x : ℤ) ^ 4 + 2 * (y : ℤ) ^ 4) * h3AZ
          + 9 * ((B : ℤ) + 2 * (y : ℤ) ^ 4 - (x : ℤ) ^ 4) * hBe
    linarith
  have hyx : y ^ 4 < x ^ 4 ∧ x ^ 4 < 4 * y ^ 4 := by
    have hs4 : (0 : ℤ) < 27 * (s : ℤ) ^ 4 := by positivity
    have h1 : (0 : ℤ) < ((x : ℤ) ^ 4 - (y : ℤ) ^ 4) * (4 * (y : ℤ) ^ 4 - (x : ℤ) ^ 4) := by linarith
    rcases mul_pos_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨by exact_mod_cast (show (y : ℤ) ^ 4 < (x : ℤ) ^ 4 by linarith),
             by exact_mod_cast (show (x : ℤ) ^ 4 < 4 * (y : ℤ) ^ 4 by linarith)⟩
    · exfalso; linarith
  have hprod_N : (x ^ 4 - y ^ 4) * (4 * y ^ 4 - x ^ 4) = 27 * s ^ 4 := by
    zify [hyx.1.le, hyx.2.le]; exact hprod_Z
  have hx4_3 : x ^ 4 % 3 = 1 := by
    have : x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases this with h | h <;> rw [Nat.pow_mod, h] <;> decide
  have hy4_3 : y ^ 4 % 3 = 1 := by
    have : y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases this with h | h <;> rw [Nat.pow_mod, h] <;> decide
  obtain ⟨P, hP⟩ : ∃ P : ℕ, x ^ 4 - y ^ 4 = 3 * P := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, 4 * y ^ 4 - x ^ 4 = 3 * Q := Nat.dvd_of_mod_eq_zero (by omega)
  have hPQ_mul : P * Q = 3 * s ^ 4 := by
    rw [hP, hQ] at hprod_N; linarith
  have hPQ_cop : P.Coprime Q := by
    apply Nat.coprime_of_dvd
    intro l hl hlP hlQ
    have hl3y4 : l ∣ 3 * y ^ 4 := by
      have : 3 * (P + Q) = 3 * y ^ 4 := by omega
      have hPQy : P + Q = y ^ 4 := by omega
      rw [← hPQy]; exact dvd_mul_of_dvd_right (dvd_add hlP hlQ) 3
    have hl_y4 : l ∣ y ^ 4 := by
      have hPQy : P + Q = y ^ 4 := by omega
      rw [← hPQy]; exact dvd_add hlP hlQ
    have hl_x4 : l ∣ x ^ 4 := by
      have h1 : 4 * (P + Q) - 3 * Q = x ^ 4 := by omega
      have hle : 3 * Q ≤ 4 * (P + Q) := by omega
      rw [← h1]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_add hlP hlQ) 4) (dvd_mul_of_dvd_right hlQ 3)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨l, hl, hl.dvd_of_dvd_pow hl_x4, hl.dvd_of_dvd_pow hl_y4⟩) hxy_cop
  have hQ_mod4 : Q % 4 = 1 := by
    have hx4_4 : x ^ 4 % 4 = 1 := by
      have : x % 4 = 1 ∨ x % 4 = 3 := by omega
      rcases this with h | h <;> rw [Nat.pow_mod, h] <;> decide
    have h4y4_4 : (4 * y ^ 4 - x ^ 4) % 4 = 3 := by omega
    omega
  have hQ_not3 : ¬ 3 ∣ Q := by
    intro h3Q
    obtain ⟨Q', rfl⟩ := h3Q
    have hmul' : P * Q' = s ^ 4 := by linarith
    have hcop' : P.Coprime Q' := hPQ_cop.coprime_mul_left_right
    obtain ⟨w, z, _, hzQ'⟩ := exists_pow_of_mul_eq_pow_nat hcop' hmul'
    have hQ'_4 : Q' % 4 = 3 := by omega
    have hz4_4 : z ^ 4 % 4 = 0 ∨ z ^ 4 % 4 = 1 := by
      have : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
      rcases this with h | h | h | h <;> rw [Nat.pow_mod, h] <;> decide
    omega
  have h3P : 3 ∣ P := by
    have h3PQ : 3 ∣ P * Q := ⟨s ^ 4, hPQ_mul⟩
    exact (Nat.prime_three.dvd_mul.mp h3PQ).resolve_right hQ_not3
  obtain ⟨P', rfl⟩ := h3P
  have hmul' : P' * Q = s ^ 4 := by linarith
  have hcop' : P'.Coprime Q := hPQ_cop.symm.coprime_mul_left_right.symm
  obtain ⟨w, z, hwP', hzQ⟩ := exists_pow_of_mul_eq_pow_nat hcop' hmul'
  have hw_pos : 0 < w := by
    by_contra h; push Not at h
    have : w = 0 := by omega
    rw [this] at hwP'; simp at hwP'; omega
  have hz_pos : 0 < z := by
    by_contra h; push Not at h
    have : z = 0 := by omega
    rw [this] at hzQ; simp at hzQ; omega
  have hy4_eq : y ^ 4 = z ^ 4 + 3 * w ^ 4 := by omega
  have hz_odd : z % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one z with h0 | h1
    · exfalso; have : Q % 2 = 0 := by rw [hzQ, Nat.pow_mod, h0]
      omega
    · exact h1
  have hw_even : w % 2 = 0 := by
    have hs4_e : s ^ 4 % 2 = 0 := by rw [Nat.pow_mod, hs_even]
    have hPQ_e : (P' * Q) % 2 = 0 := by rw [hmul']; exact hs4_e
    have hQ_o : Q % 2 = 1 := by omega
    have hP'_e : P' % 2 = 0 := by rw [Nat.mul_mod, hQ_o] at hPQ_e; omega
    rcases Nat.mod_two_eq_zero_or_one w with h0 | h1
    · exact h0
    · exfalso; have : P' % 2 = 1 := by rw [hwP', Nat.pow_mod, h1]
      omega
  have hyz_cop : y.Coprime z := by
    apply Nat.coprime_of_dvd
    intro l hl hly hlz
    have hlx4 : l ∣ x ^ 4 := by
      have : x ^ 4 = 4 * y ^ 4 - 3 * z ^ 4 := by omega
      rw [this]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_pow hly (by decide)) 4)
        (dvd_mul_of_dvd_right (dvd_pow hlz (by decide)) 3)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hl.dvd_of_dvd_pow hlx4, hly⟩) hxy_cop
  exact no_fourth_sub_three_fourth hy hz_pos hw_pos hyz_cop hy_odd hz_odd hw_even hy3 hy4_eq

lemma isCoprime_gaussian_conj {a b c r : ℕ} (hab : a.Coprime b) (hc_odd : c % 2 = 1)
    (heq : a ^ 4 + b ^ 4 = c ^ r) :
    IsCoprime (⟨(a : ℤ) ^ 2, (b : ℤ) ^ 2⟩ : GaussianInt)
      (⟨(a : ℤ) ^ 2, -((b : ℤ) ^ 2)⟩ : GaussianInt) := by
  let α : GaussianInt := ⟨(a : ℤ) ^ 2, (b : ℤ) ^ 2⟩
  let β : GaussianInt := ⟨(a : ℤ) ^ 2, -((b : ℤ) ^ 2)⟩
  have hmul : α * β = ((c : ℤ) : GaussianInt) ^ r := by
    have h1 : α * β = ⟨(a : ℤ) ^ 4 + (b : ℤ) ^ 4, 0⟩ := by
      ext <;> simp [α, β] <;> ring
    have h2 : ((c : ℤ) : GaussianInt) ^ r = ⟨(c : ℤ) ^ r, 0⟩ := by
      rw [← Int.cast_pow]; rfl
    rw [h1, h2]
    have heqZ : (a : ℤ) ^ 4 + (b : ℤ) ^ 4 = (c : ℤ) ^ r := by exact_mod_cast heq
    rw [heqZ]
  have hcop_ab2 : IsCoprime ((a : ℤ) ^ 2) ((b : ℤ) ^ 2) :=
    (Nat.isCoprime_iff_coprime.mpr hab).pow
  obtain ⟨x, y, hxy⟩ := hcop_ab2
  have hcomb : ((x : GaussianInt) + (y : GaussianInt) * ⟨0, -1⟩) * α +
      ((x : GaussianInt) - (y : GaussianInt) * ⟨0, -1⟩) * β = 2 := by
    have hxyG : (x : GaussianInt) * ((a : ℤ) ^ 2 : GaussianInt) +
        (y : GaussianInt) * ((b : ℤ) ^ 2 : GaussianInt) = 1 := by
      exact_mod_cast hxy
    have hadd : α + β = 2 * ((a : ℤ) : GaussianInt) ^ 2 := by
      ext <;> simp [α, β, sq, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
    have hsub : (α - β) * ⟨0, -1⟩ = 2 * ((b : ℤ) : GaussianInt) ^ 2 := by
      ext <;> simp [α, β, sq, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
    linear_combination 2 * hxyG + (x : GaussianInt) * hadd + (y : GaussianInt) * hsub
  have hcop2c : IsCoprime (2 : ℤ) (c : ℤ) := by
    refine ⟨-((c : ℤ) / 2), 1, ?_⟩
    omega
  have hcop2α : IsCoprime (2 : GaussianInt) α := by
    have h2cr : IsCoprime (2 : GaussianInt) (((c : ℤ) : GaussianInt) ^ r) := by
      simpa using (hcop2c.map (Int.castRingHom GaussianInt)).pow_right (n := r)
    rw [← hmul] at h2cr
    exact h2cr.of_mul_right_left
  obtain ⟨p, q, hpq⟩ := hcop2α
  refine ⟨p * ((x : GaussianInt) + (y : GaussianInt) * ⟨0, -1⟩) + q,
    p * ((x : GaussianInt) - (y : GaussianInt) * ⟨0, -1⟩), ?_⟩
  linear_combination p * hcomb + hpq

lemma gaussian_unit_eq_pow_odd {u : GaussianIntˣ} {r : ℕ} (hr : Odd r) :
    ∃ w : GaussianInt, w ^ r = (u : GaussianInt) := by
  have hnorm : Zsqrtd.norm (u : GaussianInt) = 1 := by
    have h1 : Zsqrtd.norm (u : GaussianInt) * Zsqrtd.norm ((u⁻¹ : GaussianIntˣ) : GaussianInt) = 1 := by
      rw [← Zsqrtd.norm_mul, Units.mul_inv, Zsqrtd.norm_one]
    have hn1 : 0 ≤ Zsqrtd.norm (u : GaussianInt) := GaussianInt.norm_nonneg _
    exact Int.eq_one_of_mul_eq_one_right hn1 h1
  have hsq : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by
    have : Zsqrtd.norm (u : GaussianInt) = (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 := by
      simp [Zsqrtd.norm]; ring
    linarith
  have hcases : (u : GaussianInt) = ⟨1, 0⟩ ∨ (u : GaussianInt) = ⟨-1, 0⟩ ∨
      (u : GaussianInt) = ⟨0, 1⟩ ∨ (u : GaussianInt) = ⟨0, -1⟩ := by
    have hre_bnd : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hre : (u : GaussianInt).re = 1 ∨ (u : GaussianInt).re = -1 ∨ (u : GaussianInt).re = 0 := by
      omega
    rcases hre with hr1 | hrm1 | hr0
    · left; ext <;> [exact hr1; nlinarith]
    · right; left; ext <;> [exact hrm1; nlinarith]
    · have him_bnd : -1 ≤ (u : GaussianInt).im ∧ (u : GaussianInt).im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have him : (u : GaussianInt).im = 1 ∨ (u : GaussianInt).im = -1 := by
        have hne0 : (u : GaussianInt).im ≠ 0 := by
          intro h0; rw [hr0, h0] at hsq; norm_num at hsq
        omega
      rcases him with hi1 | him1
      · right; right; left; ext <;> [exact hr0; exact hi1]
      · right; right; right; ext <;> [exact hr0; exact him1]
  have hi4 : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by ext <;> decide
  have hmi4 : (⟨0, -1⟩ : GaussianInt) ^ 4 = 1 := by ext <;> decide
  have hr4 : r % 4 = 1 ∨ r % 4 = 3 := by
    obtain ⟨k, rfl⟩ := hr; omega
  have hdiv : r = 4 * (r / 4) + r % 4 := (Nat.div_add_mod r 4).symm
  rcases hcases with h | h | h | h
  · refine ⟨1, ?_⟩; rw [one_pow, h]; rfl
  · refine ⟨-1, ?_⟩; rw [hr.neg_one_pow, h]; ext <;> simp
  · rcases hr4 with h1 | h3
    · refine ⟨⟨0, 1⟩, ?_⟩
      rw [hdiv, h1, pow_add, pow_mul, hi4, one_pow, one_mul, pow_one, h]
    · refine ⟨⟨0, -1⟩, ?_⟩
      rw [hdiv, h3, pow_add, pow_mul, hmi4, one_pow, one_mul, h]
      ext <;> decide
  · rcases hr4 with h1 | h3
    · refine ⟨⟨0, -1⟩, ?_⟩
      rw [hdiv, h1, pow_add, pow_mul, hmi4, one_pow, one_mul, pow_one, h]
    · refine ⟨⟨0, 1⟩, ?_⟩
      rw [hdiv, h3, pow_add, pow_mul, hi4, one_pow, one_mul, h]
      ext <;> decide

lemma gaussian_pow_of_fourth_sum {a b c r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hc_odd : c % 2 = 1) (hr : Odd r) (heq : a ^ 4 + b ^ 4 = c ^ r) :
    ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ Int.gcd u v = 1 ∧ (c : ℤ) = u ^ 2 + v ^ 2 ∧
      (⟨(a : ℤ) ^ 2, (b : ℤ) ^ 2⟩ : GaussianInt) = (⟨u, v⟩ : GaussianInt) ^ r := by
  let α : GaussianInt := ⟨(a : ℤ) ^ 2, (b : ℤ) ^ 2⟩
  let β : GaussianInt := ⟨(a : ℤ) ^ 2, -((b : ℤ) ^ 2)⟩
  have hcop : IsCoprime α β := isCoprime_gaussian_conj hab hc_odd heq
  have hmul : α * β = ((c : ℤ) : GaussianInt) ^ r := by
    have h1 : α * β = ⟨(a : ℤ) ^ 4 + (b : ℤ) ^ 4, 0⟩ := by
      ext <;> simp [α, β] <;> ring
    have h2 : ((c : ℤ) : GaussianInt) ^ r = ⟨(c : ℤ) ^ r, 0⟩ := by
      rw [← Int.cast_pow]; rfl
    rw [h1, h2]
    have heqZ : (a : ℤ) ^ 4 + (b : ℤ) ^ 4 = (c : ℤ) ^ r := by exact_mod_cast heq
    rw [heqZ]
  obtain ⟨γ, ε, hε⟩ := exists_associated_pow_of_associated_pow_mul hcop
    (show Associated (((c : ℤ) : GaussianInt) ^ r) (α * β) by rw [hmul])
  obtain ⟨w, hw⟩ := gaussian_unit_eq_pow_odd (u := ε) hr
  let z : GaussianInt := γ * w
  have hz_pow : z ^ r = α := by
    dsimp [z]; rw [mul_pow, hw]; exact hε
  refine ⟨z.re, z.im, ?_, ?_, ?_, ?_, ?_⟩
  · intro hu0
    have hz0 : z = ⟨0, z.im⟩ := by ext <;> [exact hu0; rfl]
    have hre0 : (z ^ r).re = 0 := by
      rw [hz0]
      obtain ⟨k, rfl⟩ := hr
      have hsq : (⟨0, z.im⟩ : GaussianInt) ^ 2 = ⟨-(z.im ^ 2), 0⟩ := by
        ext <;> simp [sq]
      have hpow : (⟨0, z.im⟩ : GaussianInt) ^ (2 * k + 1) =
          ⟨0, (-(z.im ^ 2)) ^ k * z.im⟩ := by
        rw [pow_succ, pow_mul, hsq]
        have hcast : (⟨-(z.im ^ 2), 0⟩ : GaussianInt) ^ k = ⟨(-(z.im ^ 2)) ^ k, 0⟩ := by
          change ((-(z.im ^ 2) : ℤ) : GaussianInt) ^ k = _
          rw [← Int.cast_pow]; rfl
        rw [hcast]; ext <;> simp
      rw [hpow]
    rw [hz_pow] at hre0
    simp [α] at hre0; omega
  · intro hv0
    have hz0 : z = ⟨z.re, 0⟩ := by ext <;> [rfl; exact hv0]
    have him0 : (z ^ r).im = 0 := by
      rw [hz0]
      have hcast : (⟨z.re, 0⟩ : GaussianInt) ^ r = ⟨z.re ^ r, 0⟩ := by
        change ((z.re : ℤ) : GaussianInt) ^ r = _
        rw [← Int.cast_pow]; rfl
      rw [hcast]
    rw [hz_pow] at him0
    simp [α] at him0; omega
  · by_contra hnc
    set l := (Int.gcd z.re z.im).minFac
    have hl : l.Prime := Nat.minFac_prime hnc
    have hlre : (l : ℤ) ∣ z.re :=
      (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_left z.re z.im)
    have hlim : (l : ℤ) ∣ z.im :=
      (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_right z.re z.im)
    obtain ⟨u', hu'⟩ := hlre
    obtain ⟨v', hv'⟩ := hlim
    have hldvd : ((l : ℤ) : GaussianInt) ∣ z := ⟨⟨u', v'⟩, by ext <;> simp [hu', hv']⟩
    have hr0 : r ≠ 0 := by obtain ⟨k, rfl⟩ := hr; omega
    have hlα : ((l : ℤ) : GaussianInt) ∣ α := by
      rw [← hz_pow]; exact dvd_pow hldvd hr0
    obtain ⟨q, hq⟩ := hlα
    have hla2 : (l : ℤ) ∣ (a : ℤ) ^ 2 := ⟨q.re, by
      have := congrArg Zsqrtd.re hq; simpa [α] using this⟩
    have hlb2 : (l : ℤ) ∣ (b : ℤ) ^ 2 := ⟨q.im, by
      have := congrArg Zsqrtd.im hq; simpa [α] using this⟩
    have hla : l ∣ a := hl.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by exact_mod_cast hla2))
    have hlb : l ∣ b := hl.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by exact_mod_cast hlb2))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hla, hlb⟩) hab
  · have hnorm_pow : (z.re ^ 2 + z.im ^ 2) ^ r = (c : ℤ) ^ r := by
      have h1 : Zsqrtd.norm (z ^ r) = (Zsqrtd.norm z) ^ r := map_pow Zsqrtd.normMonoidHom z r
      rw [hz_pow] at h1
      have hαn : Zsqrtd.norm α = (c : ℤ) ^ r := by
        have hZ : (a : ℤ) ^ 4 + (b : ℤ) ^ 4 = (c : ℤ) ^ r := by exact_mod_cast heq
        simp [α, Zsqrtd.norm]; linear_combination hZ
      have hzn : Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by simp [Zsqrtd.norm]; ring
      rw [hαn, hzn] at h1; exact h1.symm
    have hnat : (z.re ^ 2 + z.im ^ 2).natAbs ^ r = c ^ r := by
      have := congrArg Int.natAbs hnorm_pow
      simpa [Int.natAbs_pow] using this
    have hr0 : r ≠ 0 := by obtain ⟨k, rfl⟩ := hr; omega
    have hnat_eq : (z.re ^ 2 + z.im ^ 2).natAbs = c := Nat.pow_left_injective hr0 hnat
    have hnn : 0 ≤ z.re ^ 2 + z.im ^ 2 := by positivity
    omega
  · exact hz_pow.symm

lemma no_fourth_sum_eq_cube_aux {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hc16 : c % 16 = 1) (heq : a ^ 4 + b ^ 4 = c ^ 3)
    {u v : ℤ} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : Int.gcd u v = 1)
    (hcuv : (c : ℤ) = u ^ 2 + v ^ 2)
    (hpow : (⟨(a : ℤ) ^ 2, (b : ℤ) ^ 2⟩ : GaussianInt) = (⟨u, v⟩ : GaussianInt) ^ 3)
    (h3u : (3 : ℤ) ∣ u) : False := by
  have ha2 : (a : ℤ) ^ 2 = u * (u ^ 2 - 3 * v ^ 2) := by
    have := congrArg Zsqrtd.re hpow
    simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul] at this
    linarith
  have hb2 : (b : ℤ) ^ 2 = v * (3 * u ^ 2 - v ^ 2) := by
    have := congrArg Zsqrtd.im hpow
    simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul] at this
    linarith
  obtain ⟨u', rfl⟩ := h3u
  have hu'0 : u' ≠ 0 := by omega
  have hv3 : ¬ (3 : ℤ) ∣ v := by
    intro h3v
    have h3g : 3 ∣ Int.gcd (3 * u') v :=
      Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd ⟨u', rfl⟩ h3v)
    rw [huv] at h3g; omega
  have ha3 : 3 ∣ a := by
    have h3a2 : (3 : ℤ) ∣ (a : ℤ) ^ 2 := ⟨u' * ((3 * u') ^ 2 - 3 * v ^ 2), by linarith⟩
    exact Nat.prime_three.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by exact_mod_cast h3a2))
  obtain ⟨a', rfl⟩ := ha3
  have ha'2 : (a' : ℤ) ^ 2 = u' * (3 * u' ^ 2 - v ^ 2) := by
    push_cast at ha2; linarith
  have hcop_u' : Int.gcd u' (3 * u' ^ 2 - v ^ 2) = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    have huv' : IsCoprime u' v := (Int.isCoprime_iff_gcd_eq_one.mpr huv).of_mul_left_right
    have h1 : IsCoprime u' (-(v ^ 2)) := huv'.pow_right.neg_right
    rw [show 3 * u' ^ 2 - v ^ 2 = -(v ^ 2) + (3 * u') * u' by ring]
    exact h1.add_mul_right_right (3 * u')
  have hcop_v : Int.gcd v (27 * u' ^ 2 - v ^ 2) = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    have huv' : IsCoprime v u' := (Int.isCoprime_iff_gcd_eq_one.mpr huv).symm.of_mul_right_right
    have hv3_cop : IsCoprime v (3 : ℤ) := by
      have : v % 3 = 1 ∨ v % 3 = 2 := by omega
      rcases this with h1 | h2
      · exact ⟨1, -(v / 3), by omega⟩
      · exact ⟨-1, v / 3 + 1, by omega⟩
    have h1 : IsCoprime v (27 * u' ^ 2) :=
      (show IsCoprime v (27 : ℤ) by
        rw [show (27 : ℤ) = 3 ^ 3 by norm_num]; exact hv3_cop.pow_right).mul_right huv'.pow_right
    rw [show 27 * u' ^ 2 - v ^ 2 = 27 * u' ^ 2 + (-v) * v by ring]
    exact h1.add_mul_right_right (-v)
  have hnat_u' : u'.natAbs * (3 * u' ^ 2 - v ^ 2).natAbs = a' ^ 2 := by
    have := congrArg Int.natAbs ha'2
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this.symm
  have hnat_v : v.natAbs * (27 * u' ^ 2 - v ^ 2).natAbs = b ^ 2 := by
    have hb2' : (b : ℤ) ^ 2 = v * (27 * u' ^ 2 - v ^ 2) := by linarith
    have := congrArg Int.natAbs hb2'
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this.symm
  obtain ⟨s, A, hs_eq, hA_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop_u' hnat_u'
  obtain ⟨t, B, ht_eq, hB_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop_v hnat_v
  have hs_pos : 0 < s := by
    by_contra h; push Not at h
    have : s = 0 := by omega
    rw [this] at hs_eq; simp at hs_eq; omega
  have ht_pos : 0 < t := by
    by_contra h; push Not at h
    have : t = 0 := by omega
    rw [this] at ht_eq; simp at ht_eq; omega
  have hA_pos : 0 < A := by
    by_contra h; push Not at h
    have hA0 : A = 0 := by omega
    rw [hA0] at hA_eq; simp at hA_eq
    have : 3 * u' ^ 2 = v ^ 2 := by omega
    have : (3 : ℤ) ∣ v ^ 2 := ⟨u' ^ 2, this.symm⟩
    exact hv3 (Int.prime_three.dvd_of_dvd_pow this)
  have hB_pos : 0 < B := by
    by_contra h; push Not at h
    have hB0 : B = 0 := by omega
    rw [hB0] at hB_eq; simp at hB_eq
    have : 27 * u' ^ 2 = v ^ 2 := by omega
    have : (3 : ℤ) ∣ v ^ 2 := ⟨9 * u' ^ 2, by linarith⟩
    exact hv3 (Int.prime_three.dvd_of_dvd_pow this)
  have hu'sq : u' ^ 2 = (s : ℤ) ^ 4 := by
    have h1 : (u'.natAbs : ℤ) ^ 2 = u' ^ 2 := Int.natAbs_sq u'
    rw [← h1, hs_eq]; push_cast; ring
  have hvsq : v ^ 2 = (t : ℤ) ^ 4 := by
    have h1 : (v.natAbs : ℤ) ^ 2 = v ^ 2 := Int.natAbs_sq v
    rw [← h1, ht_eq]; push_cast; ring
  have hc_st : c = 9 * s ^ 4 + t ^ 4 := by
    have : (c : ℤ) = 9 * (s : ℤ) ^ 4 + (t : ℤ) ^ 4 := by
      rw [hcuv]; linear_combination 9 * hu'sq + hvsq
    exact_mod_cast this
  have hst_cop : s.Coprime t := by
    have h1 : (s ^ 2).Coprime (t ^ 2) := by
      rw [← hs_eq, ← ht_eq]
      exact (Int.isCoprime_iff_gcd_eq_one.mp
        ((Int.isCoprime_iff_gcd_eq_one.mpr huv).of_mul_left_right))
    exact (Nat.coprime_pow_right_iff (by decide) s t).mp
      ((Nat.coprime_pow_left_iff (by decide) s (t ^ 2)).mp h1)
  have ht3 : ¬ 3 ∣ t := by
    intro h3t
    have h3v : (3 : ℤ) ∣ v ^ 2 := by rw [hvsq]; exact dvd_pow (Int.natCast_dvd_natCast.mpr h3t) (by decide)
    exact hv3 (Int.prime_three.dvd_of_dvd_pow h3v)
  have hst_par : s % 2 = 0 ∧ t % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one s with hse | hso <;>
      rcases Nat.mod_two_eq_zero_or_one t with hte | hto
    · exfalso
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨2, Nat.prime_two, Nat.dvd_of_mod_eq_zero hse, Nat.dvd_of_mod_eq_zero hte⟩) hst_cop
    · exact ⟨hse, hto⟩
    · exfalso
      have hs4 : s ^ 4 % 16 = 1 := by
        have : s % 16 = 1 ∨ s % 16 = 3 ∨ s % 16 = 5 ∨ s % 16 = 7 ∨
               s % 16 = 9 ∨ s % 16 = 11 ∨ s % 16 = 13 ∨ s % 16 = 15 := by omega
        rcases this with h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h] <;> decide
      have ht4 : t ^ 4 % 16 = 0 := by
        obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hte
        rw [show (2 * k) ^ 4 = 16 * k ^ 4 by ring]; omega
      omega
    · exfalso
      have hs4 : s ^ 4 % 2 = 1 := by rw [Nat.pow_mod, hso]
      have ht4 : t ^ 4 % 2 = 1 := by rw [Nat.pow_mod, hto]
      omega
  have hv_neg : v < 0 := by
    by_contra h; push Not at h
    have hv_pos : 0 < v := by omega
    have hposB : 0 < 27 * u' ^ 2 - v ^ 2 := by
      have hb2' : (b : ℤ) ^ 2 = v * (27 * u' ^ 2 - v ^ 2) := by linarith
      nlinarith
    have hBeqZ : 27 * (s : ℤ) ^ 4 - (t : ℤ) ^ 4 = (B : ℤ) ^ 2 := by
      have h1 : ((27 * u' ^ 2 - v ^ 2).natAbs : ℤ) = 27 * u' ^ 2 - v ^ 2 :=
        Int.natAbs_of_nonneg hposB.le
      rw [hB_eq] at h1; push_cast at h1; linarith
    have hs4 : (s : ℤ) ^ 4 % 4 = 0 := by
      obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hst_par.1
      push_cast; rw [show (2 * (k : ℤ)) ^ 4 = 4 * (4 * (k : ℤ) ^ 4) by ring]; omega
    have ht4 : (t : ℤ) ^ 4 % 4 = 1 := by
      have : (t : ℤ) % 4 = 1 ∨ (t : ℤ) % 4 = 3 := by omega
      rcases this with h | h <;>
        simp [show (t : ℤ) ^ 4 = t * t * t * t by ring, Int.mul_emod, h]
    have hB4 : (B : ℤ) ^ 2 % 4 = 0 ∨ (B : ℤ) ^ 2 % 4 = 1 := by
      have : (B : ℤ) % 4 = 0 ∨ (B : ℤ) % 4 = 1 ∨ (B : ℤ) % 4 = 2 ∨ (B : ℤ) % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [sq, Int.mul_emod, h]
    omega
  have hnegB : 27 * u' ^ 2 - v ^ 2 < 0 := by
    have hb2' : (b : ℤ) ^ 2 = v * (27 * u' ^ 2 - v ^ 2) := by linarith
    have hbpos : (0 : ℤ) < (b : ℤ) ^ 2 := by positivity
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg hv_neg.le h
    linarith
  have heq2 : t ^ 4 = B ^ 2 + 27 * s ^ 4 := by
    have h1 : ((27 * u' ^ 2 - v ^ 2).natAbs : ℤ) = -(27 * u' ^ 2 - v ^ 2) :=
      Int.ofNat_natAbs_of_nonpos hnegB.le
    rw [hB_eq] at h1; push_cast at h1
    have hZ : (t : ℤ) ^ 4 = (B : ℤ) ^ 2 + 27 * (s : ℤ) ^ 4 := by linarith
    exact_mod_cast hZ
  have hnegA : 3 * u' ^ 2 - v ^ 2 < 0 := by linarith [sq_nonneg u']
  have heq1 : t ^ 4 = A ^ 2 + 3 * s ^ 4 := by
    have h1 : ((3 * u' ^ 2 - v ^ 2).natAbs : ℤ) = -(3 * u' ^ 2 - v ^ 2) :=
      Int.ofNat_natAbs_of_nonpos hnegA.le
    rw [hA_eq] at h1; push_cast at h1
    have hZ : (t : ℤ) ^ 4 = (A : ℤ) ^ 2 + 3 * (s : ℤ) ^ 4 := by linarith
    exact_mod_cast hZ
  exact no_ramified_cube_system hs_pos ht_pos hA_pos hB_pos hst_cop hst_par.1 hst_par.2 ht3 heq1 heq2

lemma no_fourth_sum_eq_cube {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hc16 : c % 16 = 1) : a ^ 4 + b ^ 4 ≠ c ^ 3 := by
  intro heq
  obtain ⟨u, v, hu0, hv0, huv, hcuv, hpow⟩ :=
    gaussian_pow_of_fourth_sum ha hb hab (by omega) ⟨1, rfl⟩ heq
  by_cases h3u : (3 : ℤ) ∣ u
  · exact no_fourth_sum_eq_cube_aux ha hb hab hc16 heq hu0 hv0 huv hcuv hpow h3u
  · by_cases h3v : (3 : ℤ) ∣ v
    · have hpow_swap : (⟨(b : ℤ) ^ 2, (a : ℤ) ^ 2⟩ : GaussianInt) = (⟨-v, -u⟩ : GaussianInt) ^ 3 := by
        have hre := congrArg Zsqrtd.re hpow
        have him := congrArg Zsqrtd.im hpow
        simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul] at hre him
        ext <;> simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> linarith
      have huv_swap : Int.gcd (-v) (-u) = 1 := by
        simp [Int.gcd, Int.natAbs_neg]; rw [Nat.gcd_comm]; exact huv
      exact no_fourth_sum_eq_cube_aux hb ha hab.symm hc16 (by linarith)
        (neg_ne_zero.mpr hv0) (neg_ne_zero.mpr hu0) huv_swap (by linarith) hpow_swap (dvd_neg.mpr h3v)
    · have ha2 : (a : ℤ) ^ 2 = u * (u ^ 2 - 3 * v ^ 2) := by
        have := congrArg Zsqrtd.re hpow
        simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul] at this; linarith
      have hb2 : (b : ℤ) ^ 2 = v * (3 * u ^ 2 - v ^ 2) := by
        have := congrArg Zsqrtd.im hpow
        simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul] at this; linarith
      have hcop_u : Int.gcd u (u ^ 2 - 3 * v ^ 2) = 1 := by
        apply Int.isCoprime_iff_gcd_eq_one.mp
        have hu3_cop : IsCoprime u (3 : ℤ) := by
          have : u % 3 = 1 ∨ u % 3 = 2 := by omega
          rcases this with h1 | h2
          · exact ⟨1, -(u / 3), by omega⟩
          · exact ⟨-1, u / 3 + 1, by omega⟩
        have h1 : IsCoprime u (-(3 * v ^ 2)) :=
          (hu3_cop.mul_right (Int.isCoprime_iff_gcd_eq_one.mpr huv).pow_right).neg_right
        rw [show u ^ 2 - 3 * v ^ 2 = -(3 * v ^ 2) + u * u by ring]
        exact h1.add_mul_right_right u
      have hcop_v : Int.gcd v (3 * u ^ 2 - v ^ 2) = 1 := by
        apply Int.isCoprime_iff_gcd_eq_one.mp
        have hv3_cop : IsCoprime v (3 : ℤ) := by
          have : v % 3 = 1 ∨ v % 3 = 2 := by omega
          rcases this with h1 | h2
          · exact ⟨1, -(v / 3), by omega⟩
          · exact ⟨-1, v / 3 + 1, by omega⟩
        have h1 : IsCoprime v (3 * u ^ 2) :=
          hv3_cop.mul_right (Int.isCoprime_iff_gcd_eq_one.mpr huv).symm.pow_right
        rw [show 3 * u ^ 2 - v ^ 2 = 3 * u ^ 2 + (-v) * v by ring]
        exact h1.add_mul_right_right (-v)
      have hnat_u : u.natAbs * (u ^ 2 - 3 * v ^ 2).natAbs = a ^ 2 := by
        have := congrArg Int.natAbs ha2
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this.symm
      have hnat_v : v.natAbs * (3 * u ^ 2 - v ^ 2).natAbs = b ^ 2 := by
        have := congrArg Int.natAbs hb2
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this.symm
      obtain ⟨_, A, _, hA_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop_u hnat_u
      obtain ⟨_, B, _, hB_eq⟩ := exists_pow_of_mul_eq_pow_nat hcop_v hnat_v
      have huv_par : (u ^ 2 % 4 = 1 ∧ v ^ 2 % 4 = 0) ∨ (u ^ 2 % 4 = 0 ∧ v ^ 2 % 4 = 1) := by
        have hsq4 : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := fun x => by
          have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
          rcases this with h | h | h | h <;> simp [sq, Int.mul_emod, h]
        rcases hsq4 u with hu4 | hu4 <;> rcases hsq4 v with hv4 | hv4
        · exfalso; omega
        · exact Or.inr ⟨hu4, hv4⟩
        · exact Or.inl ⟨hu4, hv4⟩
        · exfalso; omega
      have hA4 : (A : ℤ) ^ 2 % 4 = 0 ∨ (A : ℤ) ^ 2 % 4 = 1 := by
        have : (A : ℤ) % 4 = 0 ∨ (A : ℤ) % 4 = 1 ∨ (A : ℤ) % 4 = 2 ∨ (A : ℤ) % 4 = 3 := by omega
        rcases this with h | h | h | h <;> simp [sq, Int.mul_emod, h]
      have hB4 : (B : ℤ) ^ 2 % 4 = 0 ∨ (B : ℤ) ^ 2 % 4 = 1 := by
        have : (B : ℤ) % 4 = 0 ∨ (B : ℤ) % 4 = 1 ∨ (B : ℤ) % 4 = 2 ∨ (B : ℤ) % 4 = 3 := by omega
        rcases this with h | h | h | h <;> simp [sq, Int.mul_emod, h]
      have ha2_pos : (0 : ℤ) < (a : ℤ) ^ 2 := by positivity
      have hb2_pos : (0 : ℤ) < (b : ℤ) ^ 2 := by positivity
      rcases lt_or_gt_of_ne hu0 with hu_neg | hu_pos <;>
        rcases lt_or_gt_of_ne hv0 with hv_neg | hv_pos
      · have h1 : u ^ 2 - 3 * v ^ 2 < 0 := by
          by_contra h; push Not at h
          have := mul_nonpos_of_nonpos_of_nonneg hu_neg.le h; linarith
        have h2 : ((u ^ 2 - 3 * v ^ 2).natAbs : ℤ) = -(u ^ 2 - 3 * v ^ 2) :=
          Int.ofNat_natAbs_of_nonpos h1.le
        rw [hA_eq] at h2; push_cast at h2; omega
      · have h1 : u ^ 2 - 3 * v ^ 2 < 0 := by
          by_contra h; push Not at h
          have := mul_nonpos_of_nonpos_of_nonneg hu_neg.le h; linarith
        have h2 : ((u ^ 2 - 3 * v ^ 2).natAbs : ℤ) = -(u ^ 2 - 3 * v ^ 2) :=
          Int.ofNat_natAbs_of_nonpos h1.le
        have h3 : 0 < 3 * u ^ 2 - v ^ 2 := by
          by_contra h; push Not at h
          have := mul_nonpos_of_nonneg_of_nonpos hv_pos.le h; linarith
        have h4 : ((3 * u ^ 2 - v ^ 2).natAbs : ℤ) = 3 * u ^ 2 - v ^ 2 :=
          Int.natAbs_of_nonneg h3.le
        rw [hA_eq] at h2; rw [hB_eq] at h4; push_cast at h2 h4; omega
      · have h1 : 0 < u ^ 2 - 3 * v ^ 2 := by
          by_contra h; push Not at h
          have := mul_nonpos_of_nonneg_of_nonpos hu_pos.le h; linarith
        have h2 : 3 * u ^ 2 - v ^ 2 < 0 := by
          by_contra h; push Not at h
          have := mul_nonpos_of_nonpos_of_nonneg hv_neg.le h; linarith
        linarith [sq_nonneg v]
      · have h3 : 0 < 3 * u ^ 2 - v ^ 2 := by
          by_contra h; push Not at h
          have := mul_nonpos_of_nonneg_of_nonpos hv_pos.le h; linarith
        have h4 : ((3 * u ^ 2 - v ^ 2).natAbs : ℤ) = 3 * u ^ 2 - v ^ 2 :=
          Int.natAbs_of_nonneg h3.le
        rw [hB_eq] at h4; push_cast at h4; omega


private lemma odd_prime_mod_four_of_sum_sq {A B p k : ℕ} (hcop : A.Coprime B)
    (hp : p.Prime) (hp2 : 2 < p) (hk : 0 < k) (heq : A ^ 2 + B ^ 2 = p ^ k) : p % 4 = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ A ^ 2 + B ^ 2 := by
    rw [heq]; exact dvd_pow_self p (by omega)
  have hB_not : ¬ p ∣ B := by
    intro hB
    have hA2 : p ∣ A ^ 2 := by
      have hB2 : p ∣ B ^ 2 := dvd_pow hB (by decide)
      exact (Nat.dvd_add_left hB2).mp hp_dvd
    have hA : p ∣ A := hp.dvd_of_dvd_pow hA2
    have hg : p ∣ Nat.gcd A B := Nat.dvd_gcd hA hB
    rw [hcop.gcd_eq_one] at hg
    exact hp.ne_one (Nat.dvd_one.mp hg)
  have hB_ne : (B : ZMod p) ≠ 0 := by
    intro h0; exact hB_not ((ZMod.natCast_eq_zero_iff B p).mp h0)
  have hsum0 : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := by
    have h0 : ((A ^ 2 + B ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd
    simpa using h0
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(A : ZMod p) * (B : ZMod p)⁻¹, ?_⟩
    rw [← sq, mul_pow, inv_pow, eq_neg_of_add_eq_zero_left hsum0, neg_mul,
      mul_inv_cancel₀ (pow_ne_zero 2 hB_ne)]
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hp_odd
  omega

private lemma odd_pow_even_mod_eight {u e : ℕ} (hu : Odd u) (he : Even e) : u ^ e % 8 = 1 := by
  obtain ⟨k, rfl⟩ := he
  have hmod : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by
    obtain ⟨m, rfl⟩ := hu; omega
  have hsq : u ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    rcases hmod with h | h | h | h <;> rw [h] <;> decide
  have h2k : k + k = 2 * k := by omega
  rw [h2k, pow_mul, Nat.pow_mod, hsq, one_pow]
  decide

private lemma odd_pow_four_mod_sixteen {u : ℕ} (hu : Odd u) : u ^ 4 % 16 = 1 := by
  have hmod : u % 16 = 1 ∨ u % 16 = 3 ∨ u % 16 = 5 ∨ u % 16 = 7 ∨
      u % 16 = 9 ∨ u % 16 = 11 ∨ u % 16 = 13 ∨ u % 16 = 15 := by
    obtain ⟨m, rfl⟩ := hu; omega
  rw [Nat.pow_mod]
  rcases hmod with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private lemma odd_pow_mod_sixteen_one {p k : ℕ} (hp4 : p % 4 = 1) (hk : Odd k)
    (hpk16 : p ^ k % 16 = 1) : p % 16 = 1 := by
  have hcases : p % 16 = 1 ∨ p % 16 = 5 ∨ p % 16 = 9 ∨ p % 16 = 13 := by omega
  obtain ⟨m, rfl⟩ := hk
  rcases hcases with h1 | h5 | h9 | h13
  · exact h1
  · exfalso
    have hm5 : ∀ n : ℕ, 5 ^ (2 * n + 1) % 16 = 5 ∨ 5 ^ (2 * n + 1) % 16 = 13 := by
      intro n
      induction n with
      | zero => left; decide
      | succ n ih =>
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, Nat.mul_mod]
        rcases ih with h | h <;> rw [h] <;> [right; left] <;> decide
    have h1 : 5 ^ (2 * m + 1) % 16 = 1 := by rw [← h5, ← Nat.pow_mod]; exact hpk16
    rcases hm5 m with h | h <;> omega
  · exfalso
    have hm9 : 9 ^ (2 * m + 1) % 16 = 9 := by
      have h92 : 9 ^ 2 % 16 = 1 := by decide
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (9 ^ 2) m 16, h92, one_pow]; decide
    have h1 : 9 ^ (2 * m + 1) % 16 = 1 := by rw [← h9, ← Nat.pow_mod]; exact hpk16
    omega
  · exfalso
    have hm13 : ∀ n : ℕ, 13 ^ (2 * n + 1) % 16 = 13 ∨ 13 ^ (2 * n + 1) % 16 = 5 := by
      intro n
      induction n with
      | zero => left; decide
      | succ n ih =>
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, Nat.mul_mod]
        rcases ih with h | h <;> rw [h] <;> [right; left] <;> decide
    have h1 : 13 ^ (2 * m + 1) % 16 = 1 := by rw [← h13, ← Nat.pow_mod]; exact hpk16
    rcases hm13 m with h | h <;> omega

end BealR2H1R1H2R1H1

open BealR2H1R1H2R1H1 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro a b x y p k t ha hb hx hy hk hab hp2 hp hgcd heq
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hpk_odd : Odd (p ^ k) := hp_odd.pow
  have hpar : (2 ∣ a ∧ Odd b ∧ b ^ y % 8 = p ^ k % 8) ∨
      (Odd a ∧ 2 ∣ b ∧ a ^ x % 8 = p ^ k % 8) := by
    rcases Nat.even_or_odd a with hae | hao
    · left
      have h2a : 2 ∣ a := even_iff_two_dvd.mp hae
      have hbo : Odd b := by
        rcases Nat.even_or_odd b with hbe | hbo
        · exfalso
          have h2b := even_iff_two_dvd.mp hbe
          have hg := Nat.dvd_gcd h2a h2b
          rw [hab.gcd_eq_one] at hg; omega
        · exact hbo
      have h8ax : 8 ∣ a ^ x := by
        have h2x : 2 ^ x ∣ a ^ x := pow_dvd_pow_of_dvd h2a x
        have h8 : 2 ^ 3 ∣ 2 ^ x := Nat.pow_dvd_pow 2 (by omega)
        exact dvd_trans h8 h2x
      obtain ⟨m, hm⟩ := h8ax
      refine ⟨h2a, hbo, ?_⟩
      rw [← heq, hm, Nat.mul_add_mod]
    · right
      have h2b : 2 ∣ b := by
        rcases Nat.even_or_odd b with hbe | hbo
        · exact even_iff_two_dvd.mp hbe
        · exfalso
          have hax_odd : Odd (a ^ x) := hao.pow
          have hby_odd : Odd (b ^ y) := hbo.pow
          have hsum_even : Even (a ^ x + b ^ y) := hax_odd.add_odd hby_odd
          rw [heq] at hsum_even
          exact (Nat.not_even_iff_odd.mpr hpk_odd) hsum_even
      have h8by : 8 ∣ b ^ y := by
        have h2y : 2 ^ y ∣ b ^ y := pow_dvd_pow_of_dvd h2b y
        have h8 : 2 ^ 3 ∣ 2 ^ y := Nat.pow_dvd_pow 2 (by omega)
        exact dvd_trans h8 h2y
      obtain ⟨m, hm⟩ := h8by
      refine ⟨hao, h2b, ?_⟩
      rw [← heq, hm, Nat.add_mul_mod_self_left]
  refine ⟨hpar, ?_, ?_⟩
  · -- t = 1 case
    intro ht1
    subst ht1
    have hgcd2 : Nat.gcd x y = 2 := by simpa using hgcd
    have h2x : 2 ∣ x := hgcd2 ▸ Nat.gcd_dvd_left x y
    have h2y : 2 ∣ y := hgcd2 ▸ Nat.gcd_dvd_right x y
    obtain ⟨x', hx'⟩ := h2x
    obtain ⟨y', hy'⟩ := h2y
    have hsum_sq : (a ^ x') ^ 2 + (b ^ y') ^ 2 = p ^ k := by
      have h1 : (a ^ x') ^ 2 = a ^ x := by rw [← pow_mul, mul_comm, ← hx']
      have h2 : (b ^ y') ^ 2 = b ^ y := by rw [← pow_mul, mul_comm, ← hy']
      rw [h1, h2, heq]
    have hcop_sq : (a ^ x').Coprime (b ^ y') := (hab.pow_left x').pow_right y'
    have hp4 : p % 4 = 1 := odd_prime_mod_four_of_sum_sq hcop_sq hp hp2 (by omega) hsum_sq
    have hpk8 : p ^ k % 8 = 1 := by
      rcases hpar with ⟨_, hbo, hmod⟩ | ⟨hao, _, hmod⟩
      · have hby8 : b ^ y % 8 = 1 := odd_pow_even_mod_eight hbo (even_iff_two_dvd.mpr ⟨y', hy'⟩)
        omega
      · have hax8 : a ^ x % 8 = 1 := odd_pow_even_mod_eight hao (even_iff_two_dvd.mpr ⟨x', hx'⟩)
        omega
    have hp8 : p % 8 = 1 ∨ (p % 8 = 5 ∧ Even k) := by
      have h15 : p % 8 = 1 ∨ p % 8 = 5 := by omega
      rcases h15 with h1 | h5
      · exact Or.inl h1
      · right
        refine ⟨h5, ?_⟩
        rcases Nat.even_or_odd k with hke | ⟨m, rfl⟩
        · exact hke
        · exfalso
          have h5odd : 5 ^ (2 * m + 1) % 8 = 5 := by
            have h52 : 5 ^ 2 % 8 = 1 := by decide
            rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (5 ^ 2) m 8, h52, one_pow]; decide
          have h1 : 5 ^ (2 * m + 1) % 8 = 1 := by rw [← h5, ← Nat.pow_mod]; exact hpk8
          omega
    exact ⟨⟨x', hx'⟩, ⟨y', hy'⟩, hp4, hpk8, hp8⟩
  · -- t >= 2 case
    intro ht2
    have h4_2t : 4 ∣ 2 ^ t := by
      change 2 ^ 2 ∣ 2 ^ t
      exact Nat.pow_dvd_pow 2 ht2
    have h4x : 4 ∣ x := dvd_trans h4_2t (hgcd ▸ Nat.gcd_dvd_left x y)
    have h4y : 4 ∣ y := dvd_trans h4_2t (hgcd ▸ Nat.gcd_dvd_right x y)
    obtain ⟨x', hx'⟩ := h4x
    obtain ⟨y', hy'⟩ := h4y
    let A := a ^ x'
    let B := b ^ y'
    have hA_pos : 0 < A := pow_pos ha x'
    have hB_pos : 0 < B := pow_pos hb y'
    have hAB_cop : A.Coprime B := (hab.pow_left x').pow_right y'
    have hA4B4 : A ^ 4 + B ^ 4 = p ^ k := by
      have h1 : A ^ 4 = a ^ x := by dsimp only [A]; rw [← pow_mul, mul_comm, ← hx']
      have h2 : B ^ 4 = b ^ y := by dsimp only [B]; rw [← pow_mul, mul_comm, ← hy']
      rw [h1, h2, heq]
    have hsum_sq : (A ^ 2) ^ 2 + (B ^ 2) ^ 2 = p ^ k := by
      have h1 : (A ^ 2) ^ 2 = A ^ 4 := by ring
      have h2 : (B ^ 2) ^ 2 = B ^ 4 := by ring
      rw [h1, h2, hA4B4]
    have hp4 : p % 4 = 1 :=
      odd_prime_mod_four_of_sum_sq ((hAB_cop.pow_left 2).pow_right 2) hp hp2 (by omega) hsum_sq
    have hk_odd : Odd k := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
      · exfalso
        have heqZ : (A : ℤ) ^ 4 + (B : ℤ) ^ 4 = ((p : ℤ) ^ m) ^ 2 := by
          have h1 : (A : ℤ) ^ 4 + (B : ℤ) ^ 4 = (p : ℤ) ^ (m + m) := by exact_mod_cast hA4B4
          rw [h1, show m + m = m * 2 by ring, pow_mul]
        exact not_fermat_42 (by omega) (by omega) heqZ
      · exact hodd
    have hpk16 : p ^ k % 16 = 1 := by
      rcases hpar with ⟨h2a, hbo, _⟩ | ⟨hao, h2b, _⟩
      · have hx'pos : 0 < x' := by omega
        have h2A : 2 ∣ A := dvd_pow h2a (by omega)
        have h16A : 16 ∣ A ^ 4 := by
          change 2 ^ 4 ∣ A ^ 4; exact pow_dvd_pow_of_dvd h2A 4
        have hBo : Odd B := hbo.pow
        have hB16 : B ^ 4 % 16 = 1 := odd_pow_four_mod_sixteen hBo
        obtain ⟨m, hm⟩ := h16A
        rw [← hA4B4, hm, Nat.mul_add_mod, hB16]
      · have hy'pos : 0 < y' := by omega
        have h2B : 2 ∣ B := dvd_pow h2b (by omega)
        have h16B : 16 ∣ B ^ 4 := by
          change 2 ^ 4 ∣ B ^ 4; exact pow_dvd_pow_of_dvd h2B 4
        have hAo : Odd A := hao.pow
        have hA16 : A ^ 4 % 16 = 1 := odd_pow_four_mod_sixteen hAo
        obtain ⟨m, hm⟩ := h16B
        rw [← hA4B4, hm, Nat.add_mul_mod_self_left, hA16]
    have hp16 : p % 16 = 1 := odd_pow_mod_sixteen_one hp4 hk_odd hpk16
    have hk_not3 : ¬ 3 ∣ k := by
      intro h3k
      obtain ⟨m, rfl⟩ := h3k
      have hc16 : p ^ m % 16 = 1 := by
        rw [Nat.pow_mod, hp16, one_pow]; decide
      have heq3 : A ^ 4 + B ^ 4 = (p ^ m) ^ 3 := by
        rw [hA4B4, ← pow_mul, mul_comm]
      exact no_fourth_sum_eq_cube hA_pos hB_pos hAB_cop hc16 heq3
    have hk5 : 5 ≤ k := by
      obtain ⟨m, hm⟩ := hk_odd
      have hne3 : k ≠ 3 := by intro h3; exact hk_not3 (by rw [h3])
      omega
    exact ⟨⟨x', hx'⟩, ⟨y', hy'⟩, hk_odd, hk_not3, hk5, hp16⟩
