import OMAReductions.R_oeis_a309580_R1

import Mathlib

/-!
For odd primes, a proper scalar power of the Pell companion matrix exists
exactly when four divides its multiplicative order. The quadratic character of
two determines the Frobenius power of the matrix. At a split prime, the two
eigenvalues are 1+r and 1-r with product -1, so their orders impose the same
condition at two as 1+r alone. The prime two is checked directly.
-/

namespace A309580Matrix

open Matrix
open scoped Matrix

/-- The Pell companion matrix. -/
def pellMatrix (F : Type*) [Ring F] : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, 2]

private def pellShift (F : Type*) [Ring F] : Matrix (Fin 2) (Fin 2) F := !![-1, 1; 1, 1]

private def pellShape {F : Type*} [Ring F] (a b : F) :
    Matrix (Fin 2) (Fin 2) F := !![a, b; b, a + 2 * b]

theorem pellMatrix_det {F : Type*} [CommRing F] : (pellMatrix F).det = -1 := by
  simp [pellMatrix, Matrix.det_fin_two]

theorem pellMatrix_unit {F : Type*} [CommRing F] : IsUnit (pellMatrix F) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (by rw [pellMatrix_det]; exact isUnit_one.neg)

private theorem pellPowerShape {F : Type*} [CommRing F] (n : ℕ) :
    ∃ a b : F, pellMatrix F ^ n = pellShape a b ∧
      ∀ r : F, r ^ 2 = 2 → (1 + r) ^ n = a + (1 + r) * b := by
  induction n with
  | zero =>
    refine ⟨1, 0, ?_, fun r _ => by simp⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pellShape]
  | succ n ih =>
    obtain ⟨a, b, hab, hroot⟩ := ih
    refine ⟨b, a + 2 * b, ?_, ?_⟩
    · rw [pow_succ, hab]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pellMatrix, pellShape, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · intro r hr
      rw [pow_succ, hroot r hr]
      linear_combination b * hr

private theorem pellPower_eq_one_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {r : F} (hr : r ^ 2 = 2) (n : ℕ) :
    pellMatrix F ^ n = 1 ↔ (1 + r) ^ n = 1 ∧ (1 - r) ^ n = 1 := by
  obtain ⟨a, b, hab, hroot⟩ := pellPowerShape (F := F) n
  have hr0 : r ≠ 0 := by
    intro hz
    exact h2 (by simpa [hz] using hr.symm)
  have hrneg : (-r) ^ 2 = 2 := by simpa only [neg_sq] using hr
  have hp := hroot r hr
  have hm : (1 - r) ^ n = a + (1 - r) * b := by
    simpa only [sub_eq_add_neg] using hroot (-r) hrneg
  rw [hab, hp, hm]
  constructor
  · intro h
    have ha : a = 1 := by
      simpa [pellShape, Matrix.one_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) h
    have hb : b = 0 := by
      simpa [pellShape, Matrix.one_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 1) h
    simp [ha, hb]
  · rintro ⟨hplus, hminus⟩
    have hz : (2 * r) * b = 0 := by linear_combination hplus - hminus
    have hb : b = 0 := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h2 hr0)
    have ha : a = 1 := by simpa [hb] using hplus
    subst a
    subst b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pellShape]

/-- Splitting gives the same obstruction at the prime two as one eigenvalue. -/
theorem pellFourOrder_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {r : F} (hr : r ^ 2 = 2) :
    4 ∣ orderOf (pellMatrix F) ↔ 4 ∣ orderOf (1 + r) := by
  let d := orderOf (1 + r)
  let l := Nat.lcm 2 d
  have hprod : (1 + r) * (1 - r) = (-1 : F) := by
    linear_combination -hr
  have hd : d ∣ orderOf (pellMatrix F) := orderOf_dvd_iff_pow_eq_one.mpr
    ((pellPower_eq_one_iff h2 hr _).mp (pow_orderOf_eq_one _)).1
  have hl : orderOf (pellMatrix F) ∣ l := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [pellPower_eq_one_iff h2 hr]
    have he : (1 + r) ^ l = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right 2 d)
    have hsign : (-1 : F) ^ l = 1 := by
      obtain ⟨j, hj⟩ := Nat.dvd_lcm_left 2 d
      change l = _ at hj
      rw [hj, pow_mul]
      simp
    have hm : (1 + r) ^ l * (1 - r) ^ l = 1 := by
      rw [← mul_pow, hprod, hsign]
    exact ⟨he, by simpa [he] using hm⟩
  constructor
  · intro h
    have hFourL : 4 ∣ l := h.trans hl
    by_cases hEven : 2 ∣ d
    · have heq : l = d := Nat.dvd_antisymm (Nat.lcm_dvd hEven dvd_rfl) (Nat.dvd_lcm_right 2 d)
      rwa [heq] at hFourL
    · have hc : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr hEven
      change 4 ∣ Nat.lcm 2 d at hFourL
      rw [hc.lcm_eq_mul] at hFourL
      obtain ⟨j, hj⟩ := hFourL
      exact False.elim (hEven ⟨j, by omega⟩)
  · exact fun h => h.trans hd

private theorem pellShift_sq {F : Type*} [CommRing F] :
    pellShift F ^ 2 = (2 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pellShift, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two] <;> ring

private theorem pellMatrix_one_add {F : Type*} [Ring F] :
    pellMatrix F = 1 + pellShift F := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pellMatrix, pellShift, one_add_one_eq_two]

theorem pell_frobenius {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    pellMatrix (ZMod p) ^ p = 1 +
      ((2 : ZMod p) ^ (p / 2)) • pellShift (ZMod p) := by
  have hodd := (Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr hp
  have hexp : p = 2 * (p / 2) + 1 := by omega
  rw [pellMatrix_one_add, add_pow_char_of_commute p (Commute.one_left _), one_pow]
  congr 1
  rw [congrArg (fun e : ℕ => pellShift (ZMod p) ^ e) hexp, pow_succ, pow_mul, pellShift_sq, smul_pow]
  simp

private theorem pow_two_legendre {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (2 : ZMod p) ^ (p / 2) =
      if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  rw [← show (legendreSym p 2 : ZMod p) = (2 : ZMod p) ^ (p / 2) by
    simpa only [Int.cast_ofNat] using legendreSym.eq_pow p (2 : ℤ)]
  rw [legendreSym.at_two hp, ZMod.χ₈_nat_eq_if_mod_eight]
  have hm := (Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr hp
  have hodd : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hodd with h | h | h | h <;> simp [h, hm]

theorem order_divides_sub_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hmod : p % 8 = 1 ∨ p % 8 = 7) : orderOf (pellMatrix (ZMod p)) ∣ p - 1 := by
  let A := pellMatrix (ZMod p)
  have hPow : A ^ p = A := by
    rw [show A ^ p = _ from pell_frobenius hp, pow_two_legendre hp, if_pos hmod, one_smul]
    exact pellMatrix_one_add.symm
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply (pellMatrix_unit (F := ZMod p)).mul_right_cancel
  rw [← pow_succ, show p - 1 + 1 = p by omega, hPow, one_mul]

theorem power_is_neg_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hmod : ¬ (p % 8 = 1 ∨ p % 8 = 7)) :
    pellMatrix (ZMod p) ^ (p + 1) = (-1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  rw [pow_succ, pell_frobenius hp, pow_two_legendre hp, if_neg hmod,
    pellMatrix_one_add, neg_one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pellShift, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

end A309580Matrix


namespace A309580Matrix

/-- The identity is the only scalar among the distinct powers of the matrix. -/
def NoProperScalar {F : Type*} [CommSemiring F] (A : Matrix (Fin 2) (Fin 2) F) : Prop :=
  ∀ k : ℕ, k < orderOf A → (∃ t : F, A ^ k = t • 1) → k = 0

private theorem scalar_of_involution_det_one {F : Type*} [Field F]
    (A : Matrix (Fin 2) (Fin 2) F) (htwo : (2 : F) ≠ 0)
    (hsquare : A ^ 2 = 1) (hdet : A.det = 1) :
    ∃ t : F, A = t • 1 := by
  have characteristic := A.aeval_self_charpoly
  rw [Matrix.charpoly_fin_two] at characteristic
  simp only [map_add, map_sub, map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, hsquare, hdet, map_one, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul] at characteristic
  have htrace : A.trace • A = (2 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [two_smul]
    have rearrange :
        (1 : Matrix (Fin 2) (Fin 2) F) + 1 - A.trace • A = 1 - A.trace • A + 1 := by
      abel
    exact (sub_eq_zero.mp (rearrange.trans characteristic)).symm
  have htrace_ne : A.trace ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul] at htrace
    have entry := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) htrace
    exact htwo (by simpa [Matrix.smul_apply] using entry.symm)
  refine ⟨A.trace⁻¹ * 2, ?_⟩
  calc
    A = A.trace⁻¹ • (A.trace • A) := by
      rw [smul_smul, inv_mul_cancel₀ htrace_ne, one_smul]
    _ = (A.trace⁻¹ * 2) • 1 := by rw [htrace, smul_smul]

theorem scalar_iff_not_four_dvd {F : Type*} [Field F]
    (A : Matrix (Fin 2) (Fin 2) F) (htwo : (2 : F) ≠ 0)
    (hdet : A.det = -1) (horder : 0 < orderOf A) :
    NoProperScalar A ↔ ¬ 4 ∣ orderOf A := by
  constructor
  · intro noScalar hfour
    obtain ⟨d, hd⟩ := hfour
    have hlt : 2 * d < orderOf A := by omega
    have hsquare : (A ^ (2 * d)) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * d * 2 = orderOf A by omega, pow_orderOf_eq_one]
    have hdet_half : (A ^ (2 * d)).det = 1 := by
      rw [Matrix.det_pow, hdet, pow_mul]
      simp
    have hzero := noScalar (2 * d) hlt
      (scalar_of_involution_det_one _ htwo hsquare hdet_half)
    omega
  · intro hfour k hk
    rintro ⟨t, hscalar⟩
    by_contra hzero
    have hnegF : (-1 : F) ≠ 1 := by
      intro h
      apply htwo
      have eq := congrArg (fun x : F => x + 1) h.symm
      simpa only [one_add_one_eq_two, neg_add_cancel] using eq
    have hnegM : (-(1 : Matrix (Fin 2) (Fin 2) F)) ≠ 1 := by
      intro h
      apply hnegF
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) h
    have hEven : Even (orderOf A) := by
      apply (neg_one_pow_eq_one_iff_even hnegF).mp
      simpa only [Matrix.det_pow, hdet, Matrix.det_one] using
        congrArg Matrix.det (pow_orderOf_eq_one A)
    obtain ⟨d, hd⟩ := hEven
    have hd' : orderOf A = 2 * d := by omega
    have hOdd : Odd d := by
      apply Nat.not_even_iff_odd.mp
      rintro ⟨e, he⟩
      exact hfour ⟨e, by omega⟩
    have no_neg_even (u : ℕ) (hu : Even u)
        (hne : A ^ u = -(1 : Matrix (Fin 2) (Fin 2) F)) : False := by
      obtain ⟨v, hv⟩ := hu
      have hu' : u = 2 * v := by omega
      have exponent : u * d = orderOf A * v := by rw [hu', hd']; ac_rfl
      have eq : (A ^ u) ^ d = 1 := by
        rw [← pow_mul, exponent, pow_mul, pow_orderOf_eq_one, one_pow]
      rw [hne, hOdd.neg_one_pow] at eq
      exact hnegM eq
    have hsq : t ^ 2 = (-1 : F) ^ k := by
      simpa only [Matrix.det_pow, hdet, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
        mul_one] using (congrArg Matrix.det hscalar).symm
    rcases Nat.even_or_odd k with he | ho
    · rcases sq_eq_one_iff.mp (hsq.trans he.neg_one_pow) with ht | ht
      · exact pow_ne_one_of_lt_orderOf hzero hk (by simpa [ht] using hscalar)
      · exact no_neg_even k he (by simpa [ht] using hscalar)
    · have hsq_neg : t ^ 2 = -1 := hsq.trans ho.neg_one_pow
      have square_scalar :
          (t • (1 : Matrix (Fin 2) (Fin 2) F)) ^ 2 = (t ^ 2) • 1 := by
        simpa only [Algebra.algebraMap_eq_smul_one] using
          ((algebraMap F (Matrix (Fin 2) (Fin 2) F)).map_pow t 2).symm
      apply no_neg_even (k + k) ⟨k, rfl⟩
      rw [← Nat.mul_two, pow_mul, hscalar, square_scalar, hsq_neg, neg_one_smul]

theorem two_case : NoProperScalar (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 2]
  have hsquare : A ^ 2 = 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  have horder : orderOf A ≤ 2 := orderOf_le_of_pow_eq_one (by decide) hsquare
  change NoProperScalar A
  intro k hk hscalar
  by_contra hzero
  have hk1 : k = 1 := by omega
  obtain ⟨t, ht⟩ := hscalar
  rw [hk1, pow_one] at ht
  have entry := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M 0 1) ht
  have hA : A 0 1 = 1 := rfl
  have hI : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 = 0 := by decide
  exact one_ne_zero (by simpa only [hA, Matrix.smul_apply, hI, smul_eq_mul, mul_zero] using entry)

end A309580Matrix

namespace A309580Matrix

theorem pellPrimeClassification (p : ℕ) (hp : p.Prime) :
    NoProperScalar (pellMatrix (ZMod p)) ↔
      (p = 2 ∨ p % 8 = 7 ∨
        (p % 8 = 1 ∧ ∃ r : ZMod p, r ^ 2 = 2 ∧ ¬ 4 ∣ orderOf (1 + r))) := by
  by_cases hp2 : p = 2
  · subst p
    exact iff_of_true (by simpa [pellMatrix] using two_case) (Or.inl rfl)
  let _ : Fact p.Prime := ⟨hp⟩
  have ht : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
    have hge := hp.two_le
    omega
  have hOrder : 0 < orderOf (pellMatrix (ZMod p)) := by
    obtain ⟨U, hU⟩ := pellMatrix_unit (F := ZMod p)
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite U)
    apply orderOf_pos_iff.mpr
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n, hn, by simpa [hU] using congrArg Units.val he⟩
  have hcriterion := scalar_iff_not_four_dvd (pellMatrix (ZMod p)) ht pellMatrix_det hOrder
  by_cases h7 : p % 8 = 7
  · have hn : ¬4 ∣ orderOf (pellMatrix (ZMod p)) := by
      intro hd
      have hh := hd.trans (order_divides_sub_one hp2 (Or.inr h7))
      obtain ⟨m, hm⟩ := hh
      omega
    exact iff_of_true (hcriterion.mpr hn) (Or.inr (Or.inl h7))
  by_cases h1 : p % 8 = 1
  · obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl h1)
    have hr2 : r ^ 2 = 2 := by simpa [pow_two] using hr.symm
    simp [hp2, h1]
    constructor
    · intro h
      exact ⟨r, hr2, fun h4 => (hcriterion.mp h) ((pellFourOrder_iff ht hr2).mpr h4)⟩
    · rintro ⟨a, ha, hn⟩
      exact hcriterion.mpr (fun h4 => hn ((pellFourOrder_iff ht ha).mp h4))
  · have hn : ¬ NoProperScalar (pellMatrix (ZMod p)) := by
      intro h
      let A := pellMatrix (ZMod p)
      let k := (p + 1) % orderOf A
      have hk : k < orderOf A := Nat.mod_lt _ hOrder
      have hpw : A ^ k = -1 :=
        (pow_mod_orderOf A (p + 1)).trans (power_is_neg_one hp2 (by simp [h1, h7]))
      have hs : A ^ k = (-1 : ZMod p) • 1 := by simpa using hpw
      have hk0 : k = 0 := h k hk ⟨-1, hs⟩
      rw [hk0, pow_zero] at hpw
      have hentry : (1 : ZMod p) = -1 := by
        simpa [Matrix.one_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 0 0) hpw
      exact ht (by linear_combination hentry)
    simp [hp2, h7, h1, hn]

end A309580Matrix


theorem OMA.solution : OMA.R_oeis_a309580_R1.H1 := by
  intro p hp
  simpa only [A309580Matrix.NoProperScalar, A309580Matrix.pellMatrix] using
    A309580Matrix.pellPrimeClassification p hp
