import OMAStatements.S_arxiv_2610_06521
import Mathlib

open OMA.S_arxiv_2610_06521

namespace OMA.P_arxiv_2610_06521

theorem cert_ns (x y : ℤ) :
    ((246727835648)*y^6 + (-732473262080)*x*y^5 + (466469814272)*x^2*y^4 + (-204872220672)*x^3*y^3
      + (70493667328)*x^4*y^2 + (-14319026176)*x^5*y + (1180139520)*x^6) * Fns x y
    + ((-1239146496)*y^2 + (550731776)*x*y + (-59006976)*x^2) * Hns x y
    = 2 ^ 21 * 7 ^ 7 * y ^ 9 := by
  unfold Fns Hns; ring

theorem cert_sp (x y : ℤ) :
    ((689087)*y^8 + (-638666)*x*y^7 + (165669)*x^2*y^6 + (187278)*x^3*y^5 + (-641067)*x^4*y^4
      + (540225)*x^5*y^3 + (-204085)*x^6*y^2 + (36015)*x^7*y + (-2401)*x^8) * Fsp x y
    + ((2401)*y^2 + (-12005)*x*y + (2401)*x^2) * Hsp x y
    = 7 ^ 7 * y ^ 11 := by
  unfold Fsp Hsp; ring

theorem Hsp_eq (x y : ℤ) : x * Hsp x y = x ^ 10 + y * (x * ((56)*y^8 + (-315)*x*y^7 + (246)*x^2*y^6
    + (-91)*x^3*y^5 + (-126)*x^4*y^4 + (280)*x^5*y^3 + (-210)*x^6*y^2 + (77)*x^7*y + (-14)*x^8)) := by
  unfold Hsp; ring

theorem Fsp_eq (x y : ℤ) : y * Fsp x y = y ^ 4 + x * (y * (x ^ 2 - 4 * x * y + 3 * y ^ 2)) := by
  unfold Fsp; ring

theorem Fns_eq (x y : ℤ) : Fns x y = x ^ 3 + y * (-7 * x ^ 2 + 7 * x * y + 7 * y ^ 2) := by
  unfold Fns; ring

theorem Fsp_eq' (x y : ℤ) : Fsp x y = y ^ 3 + x * (x ^ 2 - 4 * x * y + 3 * y ^ 2) := by
  unfold Fsp; ring

theorem Fsp_eq'' (x y : ℤ) : Fsp x y = x ^ 3 + y * (-4 * x ^ 2 + 3 * x * y + y ^ 2) := by
  unfold Fsp; ring

theorem gcd_dvd_of (a b c : ℤ) (y : ℤ) (n : ℕ) (hy : IsCoprime y a)
    (h : (Int.gcd a b : ℤ) ∣ c * y ^ n) : (Int.gcd a b : ℤ) ∣ c := by
  have h1 : IsCoprime (Int.gcd a b : ℤ) y := (hy.of_isCoprime_of_dvd_right (Int.gcd_dvd_left a b)).symm
  exact (h1.pow_right).dvd_of_dvd_mul_right h

theorem not_both (x y : ℤ) (hc : IsCoprime x y) (p : ℤ) (hp : 1 < p) : ¬ (p ∣ x ∧ p ∣ y) := by
  rintro ⟨hx, hy⟩
  have hu := hc.isUnit_of_dvd' hx hy
  rcases Int.isUnit_iff.mp hu with h | h <;> omega

theorem v_le_one (z : ℤ) (hz : ¬ (49 : ℤ) ∣ z) : padicValInt 7 z ≤ 1 := by
  by_contra hlt
  apply hz
  have := (padicValInt_dvd_iff_of_ne_one (p := 7) (by norm_num) 2 z).mpr (Or.inr (by omega))
  norm_num at this
  exact this

theorem zmod16 : ∀ k l : ZMod 16,
    (2 * k + 1) ^ 3 - 7 * (2 * k + 1) ^ 2 * (2 * l + 1) + 7 * (2 * k + 1) * (2 * l + 1) ^ 2
      + 7 * (2 * l + 1) ^ 3 = 8 := by
  decide

theorem zmod2ns : ∀ a b : ZMod 2, ¬ (a = 0 ∧ b = 0) → ¬ (a = 1 ∧ b = 1) →
    a ^ 3 - 7 * a ^ 2 * b + 7 * a * b ^ 2 + 7 * b ^ 3 = 1 := by
  decide

theorem zmod2sp : ∀ a b : ZMod 2, ¬ (a = 0 ∧ b = 0) →
    a ^ 3 - 4 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 = 1 := by
  decide

end OMA.P_arxiv_2610_06521

open OMA.P_arxiv_2610_06521 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_06521.main := by
  refine ⟨fun x y hxy => ?_, fun x y => by unfold Fns Fsp; ring⟩
  have hc : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr hxy
  have hyFns : IsCoprime y (Fns x y) := by
    rw [Fns_eq]; exact (hc.symm.pow_right).add_mul_left_right _
  have hyFsp : IsCoprime y (Fsp x y) := by
    rw [Fsp_eq'']; exact (hc.symm.pow_right).add_mul_left_right _
  have hyxH : IsCoprime y (x * Hsp x y) := by
    rw [Hsp_eq]; exact (hc.symm.pow_right).add_mul_left_right _
  have hxyF : IsCoprime x (y * Fsp x y) := by
    rw [Fsp_eq]; exact (hc.pow_right).add_mul_left_right _
  have h7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have n7 := not_both x y hc 7 (by norm_num)
  have i7ns : (7 : ℤ) ∣ Fns x y ↔ (7 : ℤ) ∣ x := by
    rw [show Fns x y = x ^ 3 + 7 * (-(x ^ 2 * y) + x * y ^ 2 + y ^ 3) by unfold Fns; ring,
      dvd_add_left (dvd_mul_right _ _)]
    exact ⟨h7.dvd_of_dvd_pow, fun h => dvd_pow h (by norm_num)⟩
  have i7sp : (7 : ℤ) ∣ Fsp x y ↔ (7 : ℤ) ∣ x + y := by
    rw [show Fsp x y = (x + y) ^ 3 + 7 * (-(x ^ 2 * y)) by unfold Fsp; ring,
      dvd_add_left (dvd_mul_right _ _)]
    exact ⟨h7.dvd_of_dvd_pow, fun h => dvd_pow h (by norm_num)⟩
  have n49ns : ¬ (49 : ℤ) ∣ Fns x y := by
    intro h
    have hx : (7 : ℤ) ∣ x := i7ns.mp (dvd_trans ⟨7, by norm_num⟩ h)
    obtain ⟨k, hk⟩ := hx
    have e : Fns x y = 49 * (7 * k ^ 3 - 7 * k ^ 2 * y + k * y ^ 2) + 7 * y ^ 3 := by
      rw [hk]; unfold Fns; ring
    rw [e] at h
    obtain ⟨m, hm⟩ := (dvd_add_right (dvd_mul_right _ _)).mp h
    have : (7 : ℤ) ∣ y ^ 3 := ⟨m, by linarith⟩
    exact n7 ⟨⟨k, hk⟩, h7.dvd_of_dvd_pow this⟩
  have n49sp : ¬ (49 : ℤ) ∣ Fsp x y := by
    intro h
    obtain ⟨k, hk⟩ := i7sp.mp (dvd_trans ⟨7, by norm_num⟩ h)
    have e : Fsp x y = 49 * (7 * k ^ 3) - 7 * (x ^ 2 * y) := by
      rw [show Fsp x y = (x + y) ^ 3 - 7 * (x ^ 2 * y) by unfold Fsp; ring, hk]; ring
    rw [e] at h
    obtain ⟨m, hm⟩ := (dvd_sub_right (dvd_mul_right _ _)).mp h
    have h' : (7 : ℤ) ∣ x ^ 2 * y := ⟨m, by linarith⟩
    rcases h7.dvd_or_dvd h' with hx | hy
    · have hx := h7.dvd_of_dvd_pow hx
      exact n7 ⟨hx, by rw [show y = 7 * k - x by linarith]; exact dvd_sub (dvd_mul_right _ _) hx⟩
    · exact n7 ⟨by rw [show x = 7 * k - y by linarith]; exact dvd_sub (dvd_mul_right _ _) hy, hy⟩
  refine ⟨⟨?_, ?_, Int.isCoprime_iff_gcd_eq_one.mp hyFns, Int.isCoprime_iff_gcd_eq_one.mp hyFsp⟩,
    ⟨v_le_one _ n49ns, v_le_one _ n49sp, i7ns, i7sp⟩, ?_⟩
  · have h1 : (Int.gcd (Fns x y) (Hns x y) : ℤ) ∣ 2 ^ 21 * 7 ^ 7 * y ^ 9 := by
      rw [← cert_ns]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    have h2 := gcd_dvd_of _ _ _ y 9 hyFns h1
    exact_mod_cast h2
  · have hdH : (Int.gcd (x * Hsp x y) (y * Fsp x y) : ℤ) ∣ x * Hsp x y := Int.gcd_dvd_left _ _
    have hdF : (Int.gcd (x * Hsp x y) (y * Fsp x y) : ℤ) ∣ y * Fsp x y := Int.gcd_dvd_right _ _
    have hdx := (hxyF.of_isCoprime_of_dvd_right hdF).symm
    have hdy := (hyxH.of_isCoprime_of_dvd_right hdH).symm
    have hdH' := hdx.dvd_of_dvd_mul_left hdH
    have hdF' := hdy.dvd_of_dvd_mul_left hdF
    have h1 : (Int.gcd (x * Hsp x y) (y * Fsp x y) : ℤ) ∣ 7 ^ 7 * y ^ 11 := by
      rw [← cert_sp]
      exact dvd_add (dvd_mul_of_dvd_right hdF' _) (dvd_mul_of_dvd_right hdH' _)
    have h2 := hdy.pow_right.dvd_of_dvd_mul_right h1
    exact_mod_cast h2
  · have n2 := not_both x y hc 2 (by norm_num)
    have hx2 : ¬ ((x : ZMod 2) = 0 ∧ (y : ZMod 2) = 0) := by
      rintro ⟨hx, hy⟩
      exact n2 ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hx,
        (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mp hy⟩
    have hsp : Odd (Fsp x y) := by
      rw [← ZMod.intCast_eq_one_iff_odd]
      have := zmod2sp (x : ZMod 2) (y : ZMod 2) hx2
      push_cast [Fsp]
      exact this
    by_cases hodd : Odd x ∧ Odd y
    · obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := hodd
      have h16 : ((Fns x y - 8 : ℤ) : ZMod 16) = 0 := by
        have := zmod16 (k : ZMod 16) (l : ZMod 16)
        push_cast [Fns, hk, hl]
        rw [this]; ring
      have h16' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp h16
      have hv3 : padicValInt 2 (Fns x y) = 3 := by
        have a1 := (padicValInt_dvd_iff_of_ne_one (p := 2) (by norm_num) 3 (Fns x y)).mp
          (by push_cast; omega)
        have a2 : ¬ 4 ≤ padicValInt 2 (Fns x y) := fun h =>
          (by
            have := (padicValInt_dvd_iff_of_ne_one (p := 2) (by norm_num) 4 (Fns x y)).mpr (Or.inr h)
            push_cast at this
            omega)
        omega
      exact ⟨Or.inr hv3, ⟨fun _ => ⟨⟨k, hk⟩, ⟨l, hl⟩⟩, fun _ => hv3⟩, hsp⟩
    · have hns : Odd (Fns x y) := by
        rw [← ZMod.intCast_eq_one_iff_odd]
        have h11 : ¬ ((x : ZMod 2) = 1 ∧ (y : ZMod 2) = 1) := by
          rintro ⟨hx, hy⟩
          exact hodd ⟨ZMod.intCast_eq_one_iff_odd.mp hx, ZMod.intCast_eq_one_iff_odd.mp hy⟩
        have := zmod2ns (x : ZMod 2) (y : ZMod 2) hx2 h11
        push_cast [Fns]
        exact this
      have hv0 : padicValInt 2 (Fns x y) = 0 := by
        apply padicValInt.eq_zero_of_not_dvd
        push_cast
        rw [← even_iff_two_dvd]
        exact Int.not_even_iff_odd.mpr hns
      refine ⟨Or.inl hv0, ⟨fun h => by omega, fun h => absurd h hodd⟩, hsp⟩
