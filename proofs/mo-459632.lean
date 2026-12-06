import OMAStatements.S_mo_459632
import Mathlib

/-!
# Irreducibility of `s_(3) - s_(2,1) + s_(1,1,1)`

Proves `OMA.S_mo_459632.main`:
1. Simplifies `s3 - s21 + s111 = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3`.
2. Any unit in `MvPolynomial (Fin 2) ℚ` is constant (`C c`), via `finSuccEquiv`.
3. Passing to `Polynomial (MvPolynomial (Fin 2) ℚ)` via `finSuccEquiv ℚ 2` forces any
   nonconstant factorization `f * g = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3` to have a degree-1 factor
   in `X 0` whose leading coefficient is a rational constant `c ≠ 0`.
4. Evaluating at its root gives `r ^ 3 = -(X 0 ^ 3 + X 1 ^ 3)`, and plugging in `(1, 1)`
   yields `(-q) ^ 3 = 2` in `ℚ`, contradicting coprimality of numerator and denominator.
-/

open OMA.S_mo_459632

namespace OMA.P_mo_459632

open MvPolynomial

private lemma target_eq :
    s3 - s21 + s111 = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 := by
  simp only [s3, s21, s111]
  ring

private lemma eq_C_of_isEmpty (p : MvPolynomial (Fin 0) ℚ) :
    ∃ c : ℚ, p = C c := by
  refine ⟨p.coeff 0, ?_⟩
  ext m
  have hm : m = 0 := Subsingleton.elim m 0
  subst hm
  simp

private lemma finSucc_C_C (n : ℕ) (c : ℚ) :
    Polynomial.C (C c : MvPolynomial (Fin n) ℚ) = MvPolynomial.finSuccEquiv ℚ n (C c) := by
  rw [← MvPolynomial.algebraMap_eq, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin n) ℚ)
      (Polynomial (MvPolynomial (Fin n) ℚ)) c,
    ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]

private lemma eq_C_of_mul_eq_one_fin1 (a u : MvPolynomial (Fin 1) ℚ) (h : a * u = 1) :
    ∃ c : ℚ, a = C c := by
  let φ := MvPolynomial.finSuccEquiv ℚ 0
  have hmul : φ a * φ u = 1 := by
    rw [← map_mul, h, map_one]
  have ha0 : φ a ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hu0 : φ u ≠ 0 := right_ne_zero_of_mul_eq_one hmul
  have hdeg : (φ a).natDegree + (φ u).natDegree = 0 := by
    rw [← Polynomial.natDegree_mul ha0 hu0, hmul, Polynomial.natDegree_one]
  have ha_deg : (φ a).natDegree = 0 := by omega
  have ha_eq : φ a = Polynomial.C ((φ a).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero ha_deg
  obtain ⟨c, hc⟩ := eq_C_of_isEmpty ((φ a).coeff 0)
  rw [hc] at ha_eq
  refine ⟨c, φ.injective ?_⟩
  rw [ha_eq]
  exact finSucc_C_C 0 c

private lemma eq_C_of_mul_eq_one_fin2 (a u : MvPolynomial (Fin 2) ℚ) (h : a * u = 1) :
    ∃ c : ℚ, a = C c := by
  let φ := MvPolynomial.finSuccEquiv ℚ 1
  have hmul : φ a * φ u = 1 := by
    rw [← map_mul, h, map_one]
  have ha0 : φ a ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hu0 : φ u ≠ 0 := right_ne_zero_of_mul_eq_one hmul
  have hdeg : (φ a).natDegree + (φ u).natDegree = 0 := by
    rw [← Polynomial.natDegree_mul ha0 hu0, hmul, Polynomial.natDegree_one]
  have ha_deg : (φ a).natDegree = 0 := by omega
  have hu_deg : (φ u).natDegree = 0 := by omega
  have ha_eq : φ a = Polynomial.C ((φ a).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero ha_deg
  have hu_eq : φ u = Polynomial.C ((φ u).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hu_deg
  have hc0 : (φ a).coeff 0 * (φ u).coeff 0 = 1 := by
    have := congr_arg (fun p => p.coeff 0) hmul
    rw [ha_eq, hu_eq] at this
    simpa using this
  obtain ⟨c, hc⟩ := eq_C_of_mul_eq_one_fin1 ((φ a).coeff 0) ((φ u).coeff 0) hc0
  rw [hc] at ha_eq
  refine ⟨c, φ.injective ?_⟩
  rw [ha_eq]
  exact finSucc_C_C 1 c

private lemma rat_cube_ne_two (t : ℚ) : t ^ 3 ≠ 2 := by
  intro ht
  have h1 : (t.num : ℤ) ^ 3 = 2 * (t.den : ℤ) ^ 3 := by
    have hq : (t.num : ℚ) / (t.den : ℚ) = t := Rat.num_div_den t
    have hden0 : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
    have h2 : (t.num : ℚ) ^ 3 = 2 * (t.den : ℚ) ^ 3 := by
      have : ((t.num : ℚ) / (t.den : ℚ)) ^ 3 = 2 := by rw [hq, ht]
      field_simp [hden0] at this ⊢
      exact this
    exact_mod_cast h2
  have hnat : t.num.natAbs ^ 3 = 2 * t.den ^ 3 := by
    have h := congr_arg Int.natAbs h1
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h
  have hdvd_n3 : 2 ∣ t.num.natAbs ^ 3 := ⟨t.den ^ 3, hnat⟩
  have hdvd_n : 2 ∣ t.num.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd_n3
  rcases hdvd_n with ⟨k, hk⟩
  have hk_eq : t.den ^ 3 = 4 * k ^ 3 := by
    have hpow : (2 * k) ^ 3 = 2 * (4 * k ^ 3) := by ring
    rw [hk, hpow] at hnat
    omega
  have hdvd_d3 : 2 ∣ t.den ^ 3 := ⟨2 * k ^ 3, by linarith⟩
  have hdvd_d : 2 ∣ t.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd_d3
  have hcop : Nat.Coprime t.num.natAbs t.den := t.reduced
  have h2gcd : 2 ∣ Nat.gcd t.num.natAbs t.den := Nat.dvd_gcd ⟨k, hk⟩ hdvd_d
  rw [hcop] at h2gcd
  omega

private lemma finSucc_target :
    MvPolynomial.finSuccEquiv ℚ 2 (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3) =
      Polynomial.X ^ 3 + Polynomial.C (X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) ℚ) := by
  have hX1 : MvPolynomial.finSuccEquiv ℚ 2 (X 1) = Polynomial.C (X 0) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 0)
  have hX2 : MvPolynomial.finSuccEquiv ℚ 2 (X 2) = Polynomial.C (X 1) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 1)
  simp only [map_add, map_pow, MvPolynomial.finSuccEquiv_X_zero, hX1, hX2]
  rw [← Polynomial.C_pow, ← Polynomial.C_pow, add_assoc, ← Polynomial.C_add]

private lemma target_poly_natDegree :
    (Polynomial.X ^ 3 + Polynomial.C (X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) ℚ)).natDegree = 3 := by
  have hX3 : ((Polynomial.X : Polynomial (MvPolynomial (Fin 2) ℚ)) ^ 3).natDegree = 3 :=
    Polynomial.natDegree_X_pow 3
  have hCr : (Polynomial.C (X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) ℚ)).natDegree < 3 := by
    rw [Polynomial.natDegree_C]
    omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hX3]; exact hCr), hX3]

private lemma target_poly_leadingCoeff :
    (Polynomial.X ^ 3 + Polynomial.C (X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) ℚ)).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, target_poly_natDegree, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C]
  simp

private lemma target_poly_ne_zero :
    (Polynomial.X ^ 3 + Polynomial.C (X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) ℚ)) ≠ 0 := by
  intro h0
  have h := target_poly_natDegree
  rw [h0, Polynomial.natDegree_zero] at h
  omega

private lemma no_deg1_factor (f g : MvPolynomial (Fin 3) ℚ)
    (hfg : f * g = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3)
    (hdeg : (MvPolynomial.finSuccEquiv ℚ 2 f).natDegree = 1) : False := by
  let φ := MvPolynomial.finSuccEquiv ℚ 2
  change (φ f).natDegree = 1 at hdeg
  have hφ : φ f * φ g = Polynomial.X ^ 3 + Polynomial.C (X 0 ^ 3 + X 1 ^ 3) := by
    rw [← map_mul, hfg]
    exact finSucc_target
  have hlc : (φ f).leadingCoeff * (φ g).leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, hφ, target_poly_leadingCoeff]
  obtain ⟨c, hc⟩ := eq_C_of_mul_eq_one_fin2 (φ f).leadingCoeff (φ g).leadingCoeff hlc
  have hc0 : c ≠ 0 := by
    intro hc0
    rw [hc, hc0, map_zero, zero_mul] at hlc
    exact zero_ne_one hlc
  have hpf_eq : φ f = Polynomial.C (C c) * Polynomial.X + Polynomial.C ((φ f).coeff 0) := by
    apply Polynomial.ext
    intro k
    rcases k with _ | _ | k
    · simp
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C, if_pos rfl, Nat.succ_ne_zero, ↓reduceIte, mul_one, add_zero]
      rw [← hc, Polynomial.leadingCoeff, hdeg]
    · have hk1 : (1 : ℕ) ≠ k + 1 + 1 := by omega
      have hk0 : k + 1 + 1 ≠ 0 := by omega
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C, if_neg hk1, if_neg hk0, mul_zero, add_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (φ f).natDegree < k + 1 + 1)
  let r : MvPolynomial (Fin 2) ℚ := C (-c⁻¹) * (φ f).coeff 0
  have hfr : (φ f).eval r = 0 := by
    rw [hpf_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
    rw [← mul_assoc, ← map_mul]
    have hmul : c * (-c⁻¹) = -1 := by field_simp [hc0]
    rw [hmul, map_neg, map_one]
    ring
  have heval : (0 : MvPolynomial (Fin 2) ℚ) = r ^ 3 + (X 0 ^ 3 + X 1 ^ 3) := by
    have h := congr_arg (Polynomial.eval r) hφ
    rw [Polynomial.eval_mul, hfr, zero_mul] at h
    simpa [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using h
  have hr3 : r ^ 3 = -(X 0 ^ 3 + X 1 ^ 3) := by
    rw [eq_neg_iff_add_eq_zero]
    exact heval.symm
  have hpt := congr_arg (MvPolynomial.eval ![1, 1]) hr3
  simp only [map_pow, map_neg, map_add, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hpt
  have hcube : (-MvPolynomial.eval ![1, 1] r) ^ 3 = 2 := by
    ring_nf at hpt ⊢
    linarith
  exact rat_cube_ne_two (-MvPolynomial.eval ![1, 1] r) hcube

private lemma totalDegree_eq_zero_of_finSucc_natDegree_eq_zero (f g : MvPolynomial (Fin 3) ℚ)
    (hfg : f * g = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3)
    (hdeg : (MvPolynomial.finSuccEquiv ℚ 2 f).natDegree = 0) : f.totalDegree = 0 := by
  let φ := MvPolynomial.finSuccEquiv ℚ 2
  change (φ f).natDegree = 0 at hdeg
  have hφ : φ f * φ g = Polynomial.X ^ 3 + Polynomial.C (X 0 ^ 3 + X 1 ^ 3) := by
    rw [← map_mul, hfg]
    exact finSucc_target
  have hlc : (φ f).leadingCoeff * (φ g).leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, hφ, target_poly_leadingCoeff]
  obtain ⟨c, hc⟩ := eq_C_of_mul_eq_one_fin2 (φ f).leadingCoeff (φ g).leadingCoeff hlc
  have hf_eq_C : φ f = Polynomial.C (C c) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    congr 1
    rw [← hc, Polynomial.leadingCoeff, hdeg]
  have hf : f = C c := by
    apply φ.injective
    rw [hf_eq_C]
    exact finSucc_C_C 2 c
  rw [hf, MvPolynomial.totalDegree_C]

end OMA.P_mo_459632

open OMA.S_mo_459632 OMA.P_mo_459632 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_459632.main := by
  intro f g _ _ hfg
  rw [target_eq] at hfg
  let φ := MvPolynomial.finSuccEquiv ℚ 2
  have hφ : φ f * φ g = Polynomial.X ^ 3 + Polynomial.C (X 0 ^ 3 + X 1 ^ 3) := by
    rw [← map_mul, hfg]
    exact finSucc_target
  have hprod0 : φ f * φ g ≠ 0 := by
    rw [hφ]
    exact target_poly_ne_zero
  have hf0 : φ f ≠ 0 := left_ne_zero_of_mul hprod0
  have hg0 : φ g ≠ 0 := right_ne_zero_of_mul hprod0
  have hdeg_sum : (φ f).natDegree + (φ g).natDegree = 3 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, hφ, target_poly_natDegree]
  by_cases hdf0 : (φ f).natDegree = 0
  · exact Or.inl (totalDegree_eq_zero_of_finSucc_natDegree_eq_zero f g hfg hdf0)
  · by_cases hdg0 : (φ g).natDegree = 0
    · exact Or.inr (totalDegree_eq_zero_of_finSucc_natDegree_eq_zero g f (by rw [mul_comm, hfg]) hdg0)
    · have hdf_or : (φ f).natDegree = 1 ∨ (φ g).natDegree = 1 := by omega
      rcases hdf_or with hdf1 | hdg1
      · exact False.elim (no_deg1_factor f g hfg hdf1)
      · exact False.elim (no_deg1_factor g f (by rw [mul_comm, hfg]) hdg1)
