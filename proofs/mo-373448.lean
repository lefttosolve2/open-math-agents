import OMAStatements.S_mo_373448
import Mathlib

namespace OMA.P_mo_373448

open Polynomial
open scoped Classical

private noncomputable def p1 : Polynomial ℤ := C 2

private noncomputable def p2 : Polynomial ℤ := C 2 * X - 1

private noncomputable def evalHalf : Polynomial ℤ →+* ℚ :=
  Polynomial.eval₂RingHom (Int.castRingHom ℚ) (1 / 2 : ℚ)

private lemma two_dvd_poly_iff (f : Polynomial ℤ) : p1 ∣ f ↔ ∀ i : ℕ, (2 : ℤ) ∣ f.coeff i := by
  constructor
  · rintro ⟨g, rfl⟩ i
    simp [p1, coeff_C_mul]
  · intro h
    choose c hc using h
    let g : Polynomial ℤ :=
      ∑ i ∈ f.support, monomial i (c i)
    refine ⟨g, ?_⟩
    ext i
    simp only [p1, coeff_C_mul, g, finset_sum_coeff, coeff_monomial]
    by_cases hi : i ∈ f.support
    · rw [Finset.sum_eq_single i]
      · simp [hc i]
      · intro b _ hbi
        simp [hbi]
      · intro hni
        exact (hni hi).elim
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hi]
        ring
      · intro b hb
        have hbi : b ≠ i := fun h => hi (h ▸ hb)
        simp [hbi]

private lemma prime_p1_dvd_mul {f g : Polynomial ℤ} (h : p1 ∣ f * g) : p1 ∣ f ∨ p1 ∣ g := by
  by_contra hfg
  push Not at hfg
  obtain ⟨hf, hg⟩ := hfg
  rw [two_dvd_poly_iff] at hf hg h
  push Not at hf hg
  let a := Nat.find hf
  let b := Nat.find hg
  have ha : ¬ (2 : ℤ) ∣ f.coeff a := Nat.find_spec hf
  have hb : ¬ (2 : ℤ) ∣ g.coeff b := Nat.find_spec hg
  have ha_lt : ∀ i < a, (2 : ℤ) ∣ f.coeff i := fun i hi => by
    by_contra hc; exact Nat.find_min hf hi hc
  have hb_lt : ∀ j < b, (2 : ℤ) ∣ g.coeff j := fun j hj => by
    by_contra hc; exact Nat.find_min hg hj hc
  have hcoeff := h (a + b)
  rw [coeff_mul] at hcoeff
  have hsum_dvd : (2 : ℤ) ∣
      ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b), f.coeff x.1 * g.coeff x.2 := by
    apply Finset.dvd_sum
    intro x hx
    rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hne : x.1 ≠ a ∨ x.2 ≠ b := by
      by_contra hboth
      push Not at hboth
      exact hx.1 (Prod.ext hboth.1 hboth.2)
    have hlt : x.1 < a ∨ x.2 < b := by omega
    rcases hlt with h1 | h2
    · exact dvd_mul_of_dvd_left (ha_lt x.1 h1) _
    · exact dvd_mul_of_dvd_right (hb_lt x.2 h2) _
  have hab_mem : (a, b) ∈ Finset.HasAntidiagonal.antidiagonal (a + b) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hsplit : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (a + b), f.coeff x.1 * g.coeff x.2 =
      f.coeff a * g.coeff b +
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b), f.coeff x.1 * g.coeff x.2 :=
    (Finset.add_sum_erase _ _ hab_mem).symm
  rw [hsplit] at hcoeff
  have hprod : (2 : ℤ) ∣ f.coeff a * g.coeff b := (dvd_add_left hsum_dvd).mp hcoeff
  rcases Int.prime_two.dvd_mul.mp hprod with h1 | h2
  · exact ha h1
  · exact hb h2

private lemma evalHalf_p2 : evalHalf p2 = 0 := by
  simp [evalHalf, p2]

private lemma p2_dvd_iff_evalHalf_eq_zero (f : Polynomial ℤ) : p2 ∣ f ↔ evalHalf f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [map_mul, evalHalf_p2, zero_mul]
  · intro h
    induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
    | h d ih =>
      by_cases hf0 : f = 0
      · subst hf0; exact dvd_zero p2
      · by_cases hd0 : d = 0
        · rw [hd0] at hn
          have hC := Polynomial.eq_C_of_natDegree_eq_zero hn
          rw [hC] at h
          simp [evalHalf] at h
          rw [hC, h, map_zero]
          exact dvd_zero p2
        · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
          have hf_eval : evalHalf f = 0 := h
          have heval_sum : evalHalf f =
              ∑ i ∈ Finset.range (d + 1), (f.coeff i : ℚ) * (1 / 2 : ℚ) ^ i := by
            change Polynomial.eval₂ (Int.castRingHom ℚ) (1 / 2 : ℚ) f = _
            rw [Polynomial.eval₂_eq_sum_range' (f := Int.castRingHom ℚ) (x := (1 / 2 : ℚ)) (n := d + 1) (by omega)]
            simp
          rw [heval_sum] at h
          have hmul2 : ((∑ i ∈ Finset.range (d + 1), f.coeff i * 2 ^ (d - i) : ℤ) : ℚ) = 0 := by
            have h1 : (2 : ℚ) ^ d * ∑ i ∈ Finset.range (d + 1), (f.coeff i : ℚ) * (1 / 2 : ℚ) ^ i = 0 := by
              rw [h, mul_zero]
            rw [Finset.mul_sum] at h1
            push_cast
            rw [← h1]
            apply Finset.sum_congr rfl
            intro i hi
            have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hpow : (2 : ℚ) ^ d * (1 / 2 : ℚ) ^ i = (2 : ℚ) ^ (d - i) := by
              have h1 : (2 : ℚ) ^ (d - i) * (2 : ℚ) ^ i = (2 : ℚ) ^ d := by
                rw [← pow_add, Nat.sub_add_cancel hid]
              have h2 : (2 : ℚ) ^ i * (1 / 2 : ℚ) ^ i = 1 := by
                rw [← mul_pow]; norm_num
              calc (2 : ℚ) ^ d * (1 / 2 : ℚ) ^ i
                  = (2 : ℚ) ^ (d - i) * ((2 : ℚ) ^ i * (1 / 2 : ℚ) ^ i) := by rw [← h1]; ring
                _ = (2 : ℚ) ^ (d - i) := by rw [h2, mul_one]
            calc (f.coeff i : ℚ) * (2 : ℚ) ^ (d - i)
                = (f.coeff i : ℚ) * ((2 : ℚ) ^ d * (1 / 2 : ℚ) ^ i) := by rw [hpow]
              _ = (2 : ℚ) ^ d * ((f.coeff i : ℚ) * (1 / 2 : ℚ) ^ i) := by ring
          have hsumZ : ∑ i ∈ Finset.range (d + 1), f.coeff i * 2 ^ (d - i) = 0 := by
            exact_mod_cast hmul2
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hsumZ
          have h2dvd_rest : (2 : ℤ) ∣ ∑ i ∈ Finset.range d, f.coeff i * 2 ^ (d - i) := by
            apply Finset.dvd_sum
            intro i hi
            have hid : i < d := Finset.mem_range.mp hi
            have h2pow : (2 : ℤ) ∣ (2 : ℤ) ^ (d - i) := dvd_pow_self 2 (by omega)
            exact dvd_mul_of_dvd_right h2pow _
          have h2dvd_lead : (2 : ℤ) ∣ f.coeff d := by
            have : f.coeff d = -(∑ i ∈ Finset.range d, f.coeff i * 2 ^ (d - i)) := by linarith
            rw [this]
            exact dvd_neg.mpr h2dvd_rest
          obtain ⟨c, hc⟩ := h2dvd_lead
          let r : Polynomial ℤ := f - C c * X ^ (d - 1) * p2
          have hr_eval : evalHalf r = 0 := by
            simp [r, evalHalf_p2, hf_eval]
          have hr_deg : r.natDegree < d := by
            by_cases hr0 : r = 0
            · simp [hr0, hd_pos]
            · apply (Polynomial.natDegree_lt_iff_degree_lt hr0).mpr
              rw [Polynomial.degree_lt_iff_coeff_zero]
              intro m hm
              have hcoeff_r : r.coeff m =
                  f.coeff m - (2 * c * (if m = d then 1 else 0) - c * (if m = d - 1 then 1 else 0)) := by
                have hexp : C c * X ^ (d - 1) * p2 =
                    C (2 * c) * X ^ d - C c * X ^ (d - 1) := by
                  have hd1 : d - 1 + 1 = d := by omega
                  calc C c * X ^ (d - 1) * (C 2 * X - 1)
                      = C c * C 2 * (X ^ (d - 1) * X) - C c * X ^ (d - 1) := by ring
                    _ = C (2 * c) * X ^ d - C c * X ^ (d - 1) := by
                        rw [← pow_succ, hd1, ← map_mul, mul_comm c 2]
                simp only [r, hexp, coeff_sub, coeff_C_mul, coeff_X_pow]
              rw [hcoeff_r]
              by_cases hmd : m = d
              · subst hmd
                have hne : m ≠ m - 1 := by omega
                simp [hc, hne]
              · have hgt : d < m := by omega
                have hf_zero : f.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                have hne1 : m ≠ d - 1 := by omega
                simp [hf_zero, hmd, hne1]
          have hr_dvd : p2 ∣ r := ih r.natDegree hr_deg r hr_eval rfl
          have hf_eq : f = r + C c * X ^ (d - 1) * p2 := by simp [r]
          rw [hf_eq]
          exact dvd_add hr_dvd (dvd_mul_left p2 _)

private lemma prime_p2_dvd_mul {f g : Polynomial ℤ} (h : p2 ∣ f * g) : p2 ∣ f ∨ p2 ∣ g := by
  rw [p2_dvd_iff_evalHalf_eq_zero, map_mul, mul_eq_zero] at h
  rw [p2_dvd_iff_evalHalf_eq_zero, p2_dvd_iff_evalHalf_eq_zero]
  exact h

private def S : Submonoid (Polynomial ℤ) where
  carrier := {f : Polynomial ℤ | ¬ (p1 ∣ f) ∧ ¬ (p2 ∣ f)}
  one_mem' := by
    constructor
    · rw [two_dvd_poly_iff]
      intro h
      have h0 := h 0
      norm_num at h0
    · rw [p2_dvd_iff_evalHalf_eq_zero]
      simp [evalHalf]
  mul_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    exact ⟨fun h => (prime_p1_dvd_mul h).elim hf1 hg1,
      fun h => (prime_p2_dvd_mul h).elim hf2 hg2⟩

private lemma S_le_nzd : S ≤ nonZeroDivisors (Polynomial ℤ) := by
  intro f hf
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro hf0
  subst hf0
  exact hf.1 (dvd_zero p1)

private abbrev R : Type := Localization S

private instance : IsDomain R :=
  IsLocalization.isDomain_of_le_nonZeroDivisors R S_le_nzd

private lemma factor_p1 (f : Polynomial ℤ) (hf : f ≠ 0) :
    ∃ (a : ℕ) (f1 : Polynomial ℤ), f = p1 ^ a * f1 ∧ ¬ (p1 ∣ f1) := by
  have hex : ∃ n : ℕ, ¬ (p1 ^ n ∣ f) := by
    have hcoeff_ne : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
    refine ⟨(f.coeff f.natDegree).natAbs + 1, ?_⟩
    rintro ⟨g, hg⟩
    have hpow : p1 ^ ((f.coeff f.natDegree).natAbs + 1) =
        C ((2 : ℤ) ^ ((f.coeff f.natDegree).natAbs + 1)) := by
      simp [p1]
    rw [hpow] at hg
    have hc := congrArg (fun q : Polynomial ℤ => q.coeff f.natDegree) hg
    simp only [coeff_C_mul] at hc
    have hdvd : (2 : ℤ) ^ ((f.coeff f.natDegree).natAbs + 1) ∣ f.coeff f.natDegree := ⟨g.coeff f.natDegree, hc⟩
    have hle : (2 : ℕ) ^ ((f.coeff f.natDegree).natAbs + 1) ≤ (f.coeff f.natDegree).natAbs := by
      have hdvdN : (2 : ℕ) ^ ((f.coeff f.natDegree).natAbs + 1) ∣ (f.coeff f.natDegree).natAbs := by
        exact_mod_cast Int.natAbs_dvd_natAbs.mpr hdvd
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hcoeff_ne) hdvdN
    have hlt : (f.coeff f.natDegree).natAbs < 2 ^ ((f.coeff f.natDegree).natAbs + 1) :=
      lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    omega
  let n := Nat.find hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hspec : ¬ (p1 ^ n ∣ f) := Nat.find_spec hex
    rw [hn0, pow_zero] at hspec
    exact hspec (one_dvd f)
  have hdvd : p1 ^ (n - 1) ∣ f := by
    by_contra hnd
    exact Nat.find_min hex (by omega : n - 1 < n) hnd
  obtain ⟨f1, hf1⟩ := hdvd
  refine ⟨n - 1, f1, hf1, ?_⟩
  rintro ⟨g, rfl⟩
  apply Nat.find_spec hex
  refine ⟨g, ?_⟩
  calc f = p1 ^ (n - 1) * (p1 * g) := hf1
    _ = p1 ^ n * g := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn_pos]

private lemma p2_natDegree : p2.natDegree = 1 := by
  have h : p2 = C 2 * X + C (-1) := by simp [p2, sub_eq_add_neg]
  rw [h]
  compute_degree!

private lemma factor_p2 (f : Polynomial ℤ) (hf : f ≠ 0) :
    ∃ (b : ℕ) (g : Polynomial ℤ), f = p2 ^ b * g ∧ ¬ (p2 ∣ g) := by
  have hex : ∃ n : ℕ, ¬ (p2 ^ n ∣ f) := by
    refine ⟨f.natDegree + 1, ?_⟩
    rintro ⟨g, hg⟩
    have hg0 : g ≠ 0 := by
      intro h0; subst h0; simp at hg; exact hf hg
    have hp2_0 : p2 ^ (f.natDegree + 1) ≠ 0 := by
      intro h0
      have := eq_zero_of_pow_eq_zero h0
      have hdeg := p2_natDegree
      rw [this] at hdeg
      simp at hdeg
    have hdeg := congrArg Polynomial.natDegree hg
    rw [Polynomial.natDegree_mul hp2_0 hg0, Polynomial.natDegree_pow, p2_natDegree, mul_one] at hdeg
    omega
  let n := Nat.find hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hspec : ¬ (p2 ^ n ∣ f) := Nat.find_spec hex
    rw [hn0, pow_zero] at hspec
    exact hspec (one_dvd f)
  have hdvd : p2 ^ (n - 1) ∣ f := by
    by_contra hnd
    exact Nat.find_min hex (by omega : n - 1 < n) hnd
  obtain ⟨g, hg⟩ := hdvd
  refine ⟨n - 1, g, hg, ?_⟩
  rintro ⟨q, rfl⟩
  apply Nat.find_spec hex
  refine ⟨q, ?_⟩
  calc f = p2 ^ (n - 1) * (p2 * q) := hg
    _ = p2 ^ n * q := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn_pos]

private lemma factor_S (f : Polynomial ℤ) (hf : f ≠ 0) :
    ∃ (a b : ℕ) (g : Polynomial ℤ), g ∈ S ∧ f = p1 ^ a * p2 ^ b * g := by
  obtain ⟨a, f1, hf1, hnd1⟩ := factor_p1 f hf
  have hf1_ne : f1 ≠ 0 := by
    intro h0; subst h0; simp at hf1; exact hf hf1
  obtain ⟨b, g, hg, hnd2⟩ := factor_p2 f1 hf1_ne
  have hg_nd1 : ¬ (p1 ∣ g) := fun h => hnd1 (hg ▸ dvd_mul_of_dvd_right h _)
  refine ⟨a, b, g, ⟨hg_nd1, hnd2⟩, ?_⟩
  rw [hf1, hg, mul_assoc]

private noncomputable def π1 : R := algebraMap (Polynomial ℤ) R p1
private noncomputable def π2 : R := algebraMap (Polynomial ℤ) R p2

private lemma R_factor (x : R) (hx : x ≠ 0) :
    ∃ (a b : ℕ) (u : Rˣ), x = (u : R) * π1 ^ a * π2 ^ b := by
  obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.surj S x
  have hf : f ≠ 0 := by
    intro h0
    subst h0
    rw [map_zero] at hfs
    have hs_ne : algebraMap (Polynomial ℤ) R s ≠ 0 :=
      IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors R S_le_nzd (S_le_nzd s.2)
    exact hx ((mul_eq_zero.mp hfs).resolve_right hs_ne)
  obtain ⟨a, b, g, hg, rfl⟩ := factor_S f hf
  have hu_g : IsUnit (algebraMap (Polynomial ℤ) R g) := IsLocalization.map_units R ⟨g, hg⟩
  have hu_s : IsUnit (algebraMap (Polynomial ℤ) R s) := IsLocalization.map_units R s
  obtain ⟨ug, hug⟩ := hu_g
  obtain ⟨us, hus⟩ := hu_s
  refine ⟨a, b, ug * us⁻¹, ?_⟩
  apply mul_right_cancel₀ (b := (us : R)) us.ne_zero
  calc x * (us : R) = x * algebraMap (Polynomial ℤ) R s := by rw [hus]
    _ = algebraMap (Polynomial ℤ) R (p1 ^ a * p2 ^ b * g) := hfs
    _ = π1 ^ a * π2 ^ b * (ug : R) := by simp [π1, π2, hug]
    _ = ((ug * us⁻¹ : Rˣ) : R) * π1 ^ a * π2 ^ b * (us : R) := by
        simp only [Units.val_mul]
        calc π1 ^ a * π2 ^ b * (ug : R)
            = (ug : R) * 1 * π1 ^ a * π2 ^ b := by ring
          _ = (ug : R) * ((us⁻¹ : Rˣ) * (us : R)) * π1 ^ a * π2 ^ b := by rw [Units.inv_mul]
          _ = (ug : R) * (us⁻¹ : Rˣ) * π1 ^ a * π2 ^ b * (us : R) := by ring

private lemma isCoprime_π1_π2 : IsCoprime π1 π2 := by
  refine ⟨algebraMap (Polynomial ℤ) R X, -1, ?_⟩
  have h : X * p1 + (-1) * p2 = 1 := by
    simp [p1, p2]
    ring
  calc algebraMap (Polynomial ℤ) R X * π1 + (-1) * π2
      = algebraMap (Polynomial ℤ) R (X * p1 + (-1) * p2) := by simp [π1, π2]; ring
    _ = 1 := by rw [h, map_one]

private instance : IsPrincipalIdealRing R := by
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · subst hI
    exact ⟨0, by simp⟩
  · have hne : ∃ x ∈ I, x ≠ 0 := by
      by_contra h
      push Not at h
      apply hI
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx => h x hx, fun hx => hx ▸ I.zero_mem⟩
    obtain ⟨x0, hx0I, hx0_ne⟩ := hne
    obtain ⟨a0', b0', u0', hx0_eq⟩ := R_factor x0 hx0_ne
    have hA : ∃ a : ℕ, ∃ b : ℕ, π1 ^ a * π2 ^ b ∈ I := by
      refine ⟨a0', b0', ?_⟩
      have h1 : ((u0'⁻¹ : Rˣ) : R) * x0 ∈ I := I.mul_mem_left _ hx0I
      rw [hx0_eq] at h1
      convert h1 using 1
      rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
    have hB : ∃ b : ℕ, ∃ a : ℕ, π1 ^ a * π2 ^ b ∈ I := by
      obtain ⟨a, b, hab⟩ := hA
      exact ⟨b, a, hab⟩
    let a0 := Nat.find hA
    let b0 := Nat.find hB
    obtain ⟨b1, hb1⟩ := Nat.find_spec hA
    obtain ⟨a2, ha2⟩ := Nat.find_spec hB
    have hb0_le : b0 ≤ b1 := Nat.find_min' hB ⟨a0, hb1⟩
    have ha0_le : a0 ≤ a2 := Nat.find_min' hA ⟨b0, ha2⟩
    have hgen_mem : π1 ^ a0 * π2 ^ b0 ∈ I := by
      have hcop : IsCoprime (π1 ^ (a2 - a0)) (π2 ^ (b1 - b0)) :=
        (isCoprime_π1_π2.pow_left).pow_right
      obtain ⟨c, d, hcd⟩ := hcop
      have h1 : c * (π1 ^ a2 * π2 ^ b0) + d * (π1 ^ a0 * π2 ^ b1) ∈ I :=
        I.add_mem (I.mul_mem_left c ha2) (I.mul_mem_left d hb1)
      have heq : c * (π1 ^ a2 * π2 ^ b0) + d * (π1 ^ a0 * π2 ^ b1) = π1 ^ a0 * π2 ^ b0 := by
        have ha_eq : π1 ^ a2 = π1 ^ a0 * π1 ^ (a2 - a0) := by
          rw [← pow_add, Nat.add_sub_of_le ha0_le]
        have hb_eq : π2 ^ b1 = π2 ^ b0 * π2 ^ (b1 - b0) := by
          rw [← pow_add, Nat.add_sub_of_le hb0_le]
        calc c * (π1 ^ a2 * π2 ^ b0) + d * (π1 ^ a0 * π2 ^ b1)
            = (c * π1 ^ (a2 - a0) + d * π2 ^ (b1 - b0)) * (π1 ^ a0 * π2 ^ b0) := by
                rw [ha_eq, hb_eq]; ring
          _ = 1 * (π1 ^ a0 * π2 ^ b0) := by rw [hcd]
          _ = π1 ^ a0 * π2 ^ b0 := one_mul _
      rwa [heq] at h1
    refine ⟨π1 ^ a0 * π2 ^ b0, ?_⟩
    apply le_antisymm
    · intro x hxI
      rw [Ideal.mem_span_singleton]
      by_cases hx0 : x = 0
      · subst hx0; exact dvd_zero _
      · obtain ⟨a, b, u, rfl⟩ := R_factor x hx0
        have hmem_ab : π1 ^ a * π2 ^ b ∈ I := by
          have h1 : ((u⁻¹ : Rˣ) : R) * ((u : R) * π1 ^ a * π2 ^ b) ∈ I := I.mul_mem_left _ hxI
          convert h1 using 1
          rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
        have ha_ge : a0 ≤ a := Nat.find_min' hA ⟨b, hmem_ab⟩
        have hb_ge : b0 ≤ b := Nat.find_min' hB ⟨a, hmem_ab⟩
        refine ⟨(u : R) * π1 ^ (a - a0) * π2 ^ (b - b0), ?_⟩
        have ha_eq : π1 ^ a = π1 ^ a0 * π1 ^ (a - a0) := by
          rw [← pow_add, Nat.add_sub_of_le ha_ge]
        have hb_eq : π2 ^ b = π2 ^ b0 * π2 ^ (b - b0) := by
          rw [← pow_add, Nat.add_sub_of_le hb_ge]
        rw [ha_eq, hb_eq]
        ring
    · rw [Ideal.span_singleton_le_iff_mem]
      exact hgen_mem

private lemma R_no_divisible :
    ¬ ∃ r : R, r ≠ 0 ∧ ∀ n : ℤ, n ≠ 0 → ∃ s : R, n • s = r := by
  rintro ⟨r, hr0, hdiv⟩
  obtain ⟨⟨f, u⟩, hfu⟩ := IsLocalization.surj S r
  have hf0 : f ≠ 0 := by
    intro h0
    subst h0
    rw [map_zero] at hfu
    have hu_ne : algebraMap (Polynomial ℤ) R u ≠ 0 :=
      IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors R S_le_nzd (S_le_nzd u.2)
    exact hr0 ((mul_eq_zero.mp hfu).resolve_right hu_ne)
  obtain ⟨a, f1, hf1, hnd1⟩ := factor_p1 f hf0
  obtain ⟨t, ht⟩ := hdiv ((2 : ℤ) ^ (a + 1)) (by positivity)
  obtain ⟨⟨h, v⟩, hhv⟩ := IsLocalization.surj S t
  have hcast : algebraMap (Polynomial ℤ) R (p1 ^ (a + 1) * h * u) =
      algebraMap (Polynomial ℤ) R (f * v) := by
    have h1 : (((2 : ℤ) ^ (a + 1) : ℤ) : R) * (t * algebraMap (Polynomial ℤ) R v) *
        algebraMap (Polynomial ℤ) R u = r * algebraMap (Polynomial ℤ) R u *
        algebraMap (Polynomial ℤ) R v := by
      rw [zsmul_eq_mul] at ht
      rw [← ht]
      ring
    rw [hhv, hfu] at h1
    have hp1_cast : (((2 : ℤ) ^ (a + 1) : ℤ) : R) = algebraMap (Polynomial ℤ) R (p1 ^ (a + 1)) := by
      simp [p1, map_pow, map_ofNat]
    rw [hp1_cast] at h1
    simpa [map_mul, mul_assoc] using h1
  have hinj := IsLocalization.injective R S_le_nzd hcast
  rw [hf1] at hinj
  have hcancel : p1 * (h * u) = f1 * v := by
    have hpow : p1 ^ (a + 1) = p1 ^ a * p1 := pow_succ p1 a
    rw [hpow] at hinj
    have hp1a_ne : p1 ^ a ≠ 0 := by
      intro h0
      have hp1_0 := eq_zero_of_pow_eq_zero h0
      have hc := congrArg (fun q : Polynomial ℤ => q.coeff 0) hp1_0
      simp [p1] at hc
    apply mul_left_cancel₀ hp1a_ne
    calc p1 ^ a * (p1 * (h * u)) = p1 ^ a * p1 * h * u := by ring
      _ = p1 ^ a * f1 * v := hinj
      _ = p1 ^ a * (f1 * v) := by ring
  have hdvd : p1 ∣ f1 * v := ⟨h * u, hcancel.symm⟩
  rcases prime_p1_dvd_mul hdvd with h1 | h2
  · exact hnd1 h1
  · exact v.2.1 h2

private abbrev M : Type := R ⧸ Ideal.span ({π2} : Set R)

private lemma int_factor_two (n : ℤ) (hn : n ≠ 0) :
    ∃ (k : ℕ) (m : ℤ), n = (2 : ℤ) ^ k * m ∧ ¬ ((2 : ℤ) ∣ m) ∧ m ≠ 0 := by
  induction ha : n.natAbs using Nat.strong_induction_on generalizing n with
  | h d ih =>
    by_cases h2 : (2 : ℤ) ∣ n
    · obtain ⟨q, rfl⟩ := h2
      have hq0 : q ≠ 0 := fun h0 => hn (by simp [h0])
      have hlt : q.natAbs < d := by
        rw [← ha, Int.natAbs_mul]
        have hpos : 0 < q.natAbs := Int.natAbs_pos.mpr hq0
        have h2abs : (2 : ℤ).natAbs = 2 := rfl
        rw [h2abs]
        omega
      obtain ⟨k, m, hqm, hnd, hm0⟩ := ih q.natAbs hlt q hq0 rfl
      refine ⟨k + 1, m, ?_, hnd, hm0⟩
      rw [hqm, pow_succ']
      ring
    · exact ⟨0, n, by simp, h2, hn⟩

private lemma M_has_divisible :
    ∃ x : M, x ≠ 0 ∧ ∀ n : ℤ, n ≠ 0 → ∃ y : M, n • y = x := by
  let q := Ideal.Quotient.mk (Ideal.span ({π2} : Set R))
  refine ⟨q 1, ?_, ?_⟩
  · intro h0
    have hmem : (1 : R) ∈ Ideal.span ({π2} : Set R) := Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    obtain ⟨⟨h, v⟩, hhv⟩ := IsLocalization.surj S t
    have hcast : algebraMap (Polynomial ℤ) R (p2 * h) = algebraMap (Polynomial ℤ) R v := by
      calc algebraMap (Polynomial ℤ) R (p2 * h)
          = π2 * algebraMap (Polynomial ℤ) R h := by simp [π2]
        _ = π2 * (t * algebraMap (Polynomial ℤ) R v) := by rw [hhv]
        _ = (π2 * t) * algebraMap (Polynomial ℤ) R v := by ring
        _ = 1 * algebraMap (Polynomial ℤ) R v := by rw [← ht]
        _ = algebraMap (Polynomial ℤ) R v := one_mul _
    have hinj := IsLocalization.injective R S_le_nzd hcast
    exact v.2.2 ⟨h, hinj.symm⟩
  · intro n hn
    obtain ⟨k, m, rfl, hnd2, hm0⟩ := int_factor_two n hn
    have hCm_S : C m ∈ S := by
      refine ⟨?_, ?_⟩
      · rw [two_dvd_poly_iff]
        intro h
        have h0 := h 0
        simp at h0
        exact hnd2 h0
      · rw [p2_dvd_iff_evalHalf_eq_zero]
        simp [evalHalf]
        exact hm0
    obtain ⟨um, hum⟩ := IsLocalization.map_units R ⟨C m, hCm_S⟩
    let xR : R := algebraMap (Polynomial ℤ) R X
    refine ⟨q (xR ^ k * (um⁻¹ : Rˣ)), ?_⟩
    have h2x : q (π1 * xR) = q 1 := by
      rw [← sub_eq_zero, ← map_sub]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [Ideal.mem_span_singleton]
      refine ⟨1, ?_⟩
      rw [mul_one]
      have h : p1 * X - 1 = p2 := by simp [p1, p2]
      calc π1 * xR - 1 = algebraMap (Polynomial ℤ) R (p1 * X - 1) := by simp [π1, xR]
        _ = π2 := by rw [h]; rfl
    have h2k : q (π1 ^ k * xR ^ k) = q 1 := by
      rw [← mul_pow, map_pow, h2x, map_one]
      exact one_pow (M := M) k
    have hcast_n : (((2 : ℤ) ^ k * m : ℤ) : R) = π1 ^ k * (um : R) := by
      rw [hum]
      simp [π1, p1, map_ofNat]
    rw [← map_zsmul, zsmul_eq_mul, hcast_n]
    have hmul : π1 ^ k * (um : R) * (xR ^ k * (um⁻¹ : Rˣ)) = π1 ^ k * xR ^ k := by
      calc π1 ^ k * (um : R) * (xR ^ k * (um⁻¹ : Rˣ))
          = (π1 ^ k * xR ^ k) * ((um : R) * (um⁻¹ : Rˣ)) := by ring
        _ = (π1 ^ k * xR ^ k) * 1 := by rw [Units.mul_inv]
        _ = π1 ^ k * xR ^ k := mul_one _
    rw [hmul, h2k]

end OMA.P_mo_373448

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373448.main) := by
  intro h
  have hres := h OMA.P_mo_373448.R OMA.P_mo_373448.M OMA.P_mo_373448.M_has_divisible
  exact OMA.P_mo_373448.R_no_divisible hres
