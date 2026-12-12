import OMAStatements.S_mo_217902

namespace OMA.P_mo_217902

open OMA.S_mo_217902

/-! ## 1. Order Conductor Universal Property & Mod-Conductor Invariance -/

private theorem orderConductor_le_iff {R : Type} [CommRing R] (O : Subring R) (I : Ideal R) :
    I ≤ orderConductor O ↔ ∀ x ∈ I, x ∈ O := by
  constructor
  · intro h x hx
    have h1 : x * 1 ∈ O := h hx 1
    rwa [mul_one] at h1
  · intro h x hx r
    have hrx : r * x ∈ I := I.smul_mem r hx
    rw [mul_comm] at hrx
    exact h (x * r) hrx

private theorem orderConductor_eq_one_iff {R : Type} [CommRing R] (O : Subring R) :
    orderConductor O = principalIdeal (1 : R) ↔ ∀ r : R, r ∈ O := by
  constructor
  · intro h r
    have h1 : (1 : R) ∈ principalIdeal (1 : R) := ⟨1, (mul_one 1).symm⟩
    rw [← h] at h1
    have hr : (1 : R) * r ∈ O := h1 r
    rwa [one_mul] at hr
  · intro h
    apply SetLike.ext
    intro x
    constructor
    · intro _
      exact ⟨x, (mul_one x).symm⟩
    · intro _ r
      exact h (x * r)

private theorem unit_mul_mem_of_mk_eq {R : Type} [CommRing R] (O : Subring R) {x y : R}
    (hxy : Ideal.Quotient.mk (orderConductor O) x = Ideal.Quotient.mk (orderConductor O) y)
    (hx : ∃ u : Rˣ, (u : R) * x ∈ O) : ∃ u : Rˣ, (u : R) * y ∈ O := by
  obtain ⟨u, hu⟩ := hx
  have hsub : x - y ∈ orderConductor O := Ideal.Quotient.eq.mp hxy
  have hdiff : (x - y) * (u : R) ∈ O := hsub (u : R)
  refine ⟨u, ?_⟩
  have heq : (u : R) * y = (u : R) * x - (x - y) * (u : R) := by
    rw [sub_mul, mul_comm x (u : R), mul_comm y (u : R), sub_sub_cancel]
  rw [heq]
  exact O.sub_mem hu hdiff

private theorem part1 (R : Type) [CommRing R] (O : Subring R) :
    (∀ I : Ideal R, I ≤ orderConductor O ↔ ∀ x ∈ I, x ∈ O) ∧
    (orderConductor O = principalIdeal (1 : R) ↔ ∀ r : R, r ∈ O) ∧
    (∀ x y : R,
      Ideal.Quotient.mk (orderConductor O) x = Ideal.Quotient.mk (orderConductor O) y →
      ((∃ u : Rˣ, (u : R) * x ∈ O) ↔ (∃ u : Rˣ, (u : R) * y ∈ O))) := by
  refine ⟨orderConductor_le_iff O, orderConductor_eq_one_iff O, fun x y hxy => ?_⟩
  exact ⟨unit_mul_mem_of_mk_eq O hxy, unit_mul_mem_of_mk_eq O hxy.symm⟩

/-! ## 2. Class-Field-Theoretic Conductor Divisibility -/

private theorem part2 (R : Type) [CommRing R] (O : Subring R) :
    IsDefiningModulus O (orderConductor O) ∧
    (∀ M₁ M₂ : Ideal R, M₂ ≤ M₁ → IsDefiningModulus O M₁ → IsDefiningModulus O M₂) ∧
    (IsDefiningModulus O (principalIdeal (1 : R)) ↔
      ∀ x : R, IsUnit (Ideal.Quotient.mk (orderConductor O) x) →
        ∃ u : Rˣ, (u : R) * x ∈ O) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _ hx1
    have hsub : x - 1 ∈ orderConductor O := by
      apply Ideal.Quotient.eq.mp
      rw [hx1, map_one]
    have hx1O : (x - 1) * 1 ∈ O := hsub 1
    rw [mul_one] at hx1O
    refine ⟨1, ?_⟩
    have heq : ((1 : Rˣ) : R) * x = (x - 1) + 1 := by
      rw [Units.val_one, one_mul, sub_add_cancel]
    rw [heq]
    exact O.add_mem hx1O O.one_mem
  · intro M₁ M₂ hle hM₁ x hcop hx2
    have hsub2 : x - 1 ∈ M₂ := by
      apply Ideal.Quotient.eq.mp
      rw [hx2, map_one]
    have hx1 : Ideal.Quotient.mk M₁ x = 1 := by
      rw [← map_one (Ideal.Quotient.mk M₁)]
      exact Ideal.Quotient.eq.mpr (hle hsub2)
    exact hM₁ x hcop hx1
  · constructor
    · intro h x hcop
      have hx1 : Ideal.Quotient.mk (principalIdeal (1 : R)) x = 1 := by
        rw [← map_one (Ideal.Quotient.mk (principalIdeal (1 : R)))]
        exact Ideal.Quotient.eq.mpr ⟨x - 1, (mul_one (x - 1)).symm⟩
      exact h x hcop hx1
    · intro h x hcop _
      exact h x hcop

/-! ## 3. Gaussian Integer Orders `𝒪_f = ℤ[f i] ⊂ ℤ[i]` -/

private def gaussNorm (z : GaussInt) : Int :=
  z.re * z.re + z.im * z.im

private theorem gaussNorm_mul (z w : GaussInt) :
    gaussNorm (z * w) = gaussNorm z * gaussNorm w := by
  cases z with | mk a b =>
  cases w with | mk c d =>
  show (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) =
    (a * a + b * b) * (c * c + d * d)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add]
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h1 : a * c * (a * c) = a * a * (c * c) := by
    rw [Int.mul_assoc, ← Int.mul_assoc c a c, Int.mul_comm c a, Int.mul_assoc a c c, ← Int.mul_assoc]
  have h2 : b * d * (b * d) = b * b * (d * d) := by
    rw [Int.mul_assoc, ← Int.mul_assoc d b d, Int.mul_comm d b, Int.mul_assoc b d d, ← Int.mul_assoc]
  have h3 : a * d * (a * d) = a * a * (d * d) := by
    rw [Int.mul_assoc, ← Int.mul_assoc d a d, Int.mul_comm d a, Int.mul_assoc a d d, ← Int.mul_assoc]
  have h4 : b * c * (b * c) = b * b * (c * c) := by
    rw [Int.mul_assoc, ← Int.mul_assoc c b c, Int.mul_comm c b, Int.mul_assoc b c c, ← Int.mul_assoc]
  have h5 : a * c * (b * d) = a * d * (b * c) := by
    rw [Int.mul_assoc, ← Int.mul_assoc c b d, Int.mul_comm c b, Int.mul_assoc b c d,
      Int.mul_comm c d, ← Int.mul_assoc b d c, Int.mul_comm b d, Int.mul_assoc d b c, ← Int.mul_assoc]
  have h6 : b * d * (a * c) = b * c * (a * d) := by
    rw [Int.mul_comm (b * d) (a * c), h5, Int.mul_comm (a * d) (b * c)]
  rw [h1, h2, h3, h4, h5, h6]
  omega

private theorem sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact Int.mul_nonneg ha ha
  · have hna : 0 ≤ -a := by omega
    have h : a * a = (-a) * (-a) := by rw [Int.neg_mul_neg]
    rw [h]
    exact Int.mul_nonneg hna hna

private theorem sq_eq_one_or_zero {a : Int} (h : a * a ≤ 1) :
    a = -1 ∨ a = 0 ∨ a = 1 := by
  by_cases h1 : a ≤ -2
  · have hneg : 2 ≤ -a := by omega
    have hmul : 4 ≤ (-a) * (-a) := by
      calc (4 : Int) = 2 * 2 := rfl
        _ ≤ (-a) * 2 := Int.mul_le_mul_of_nonneg_right hneg (by omega)
        _ ≤ (-a) * (-a) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
    rw [Int.neg_mul_neg] at hmul
    omega
  · by_cases h2 : 2 ≤ a
    · have hmul : 4 ≤ a * a := by
        calc (4 : Int) = 2 * 2 := rfl
          _ ≤ a * 2 := Int.mul_le_mul_of_nonneg_right h2 (by omega)
          _ ≤ a * a := Int.mul_le_mul_of_nonneg_left h2 (by omega)
      omega
    · omega

private theorem gaussInt_unit_cases (u : GaussIntˣ) :
    (u : GaussInt) = ⟨1, 0⟩ ∨ (u : GaussInt) = ⟨-1, 0⟩ ∨
    (u : GaussInt) = ⟨0, 1⟩ ∨ (u : GaussInt) = ⟨0, -1⟩ := by
  have hmul : gaussNorm (u : GaussInt) * gaussNorm ((u⁻¹ : GaussIntˣ) : GaussInt) = 1 := by
    rw [← gaussNorm_mul, Units.mul_inv]
    rfl
  have hnu : 0 ≤ gaussNorm (u : GaussInt) :=
    Int.add_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  have hnv : 0 ≤ gaussNorm ((u⁻¹ : GaussIntˣ) : GaussInt) :=
    Int.add_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  have hnu1 : gaussNorm (u : GaussInt) = 1 := by
    by_cases h0 : gaussNorm (u : GaussInt) = 0
    · rw [h0, Int.zero_mul] at hmul; omega
    · by_cases h2 : 2 ≤ gaussNorm (u : GaussInt)
      · by_cases hv0 : gaussNorm ((u⁻¹ : GaussIntˣ) : GaussInt) = 0
        · rw [hv0, Int.mul_zero] at hmul; omega
        · have hv1 : 1 ≤ gaussNorm ((u⁻¹ : GaussIntˣ) : GaussInt) := by omega
          have hge : 2 ≤ gaussNorm (u : GaussInt) * gaussNorm ((u⁻¹ : GaussIntˣ) : GaussInt) := by
            calc (2 : Int) = 2 * 1 := rfl
              _ ≤ gaussNorm (u : GaussInt) * 1 := Int.mul_le_mul_of_nonneg_right h2 (by omega)
              _ ≤ gaussNorm (u : GaussInt) * gaussNorm ((u⁻¹ : GaussIntˣ) : GaussInt) :=
                Int.mul_le_mul_of_nonneg_left hv1 (by omega)
          omega
      · omega
  have hre_sq : (u : GaussInt).re * (u : GaussInt).re ≤ 1 := by
    have := sq_nonneg_int (u : GaussInt).im
    unfold gaussNorm at hnu1; omega
  have him_sq : (u : GaussInt).im * (u : GaussInt).im ≤ 1 := by
    have := sq_nonneg_int (u : GaussInt).re
    unfold gaussNorm at hnu1; omega
  rcases sq_eq_one_or_zero hre_sq with hr | hr | hr <;>
    rcases sq_eq_one_or_zero him_sq with hi | hi | hi <;>
    (unfold gaussNorm at hnu1; rw [hr, hi] at hnu1)
  all_goals try omega
  · right; left; exact congrArg₂ GaussInt.mk hr hi
  · right; right; right; exact congrArg₂ GaussInt.mk hr hi
  · right; right; left; exact congrArg₂ GaussInt.mk hr hi
  · left; exact congrArg₂ GaussInt.mk hr hi

private def gaussUnitI : GaussIntˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, -1⟩
  val_inv := rfl
  inv_val := rfl

private theorem orderConductor_gaussOrder (f : Nat) :
    orderConductor (gaussOrder f) = principalIdeal (⟨(f : Int), 0⟩ : GaussInt) := by
  apply SetLike.ext
  intro z
  constructor
  · intro hz
    have h1 : z * (⟨1, 0⟩ : GaussInt) ∈ gaussOrder f := hz ⟨1, 0⟩
    have hi : z * (⟨0, 1⟩ : GaussInt) ∈ gaussOrder f := hz ⟨0, 1⟩
    have hzim : (f : Int) ∣ z.im := by
      have : (z * (⟨1, 0⟩ : GaussInt)).im = z.im := by
        show z.re * 0 + z.im * 1 = z.im
        rw [Int.mul_zero, Int.mul_one, Int.zero_add]
      rw [← this]
      exact h1
    have hzre : (f : Int) ∣ z.re := by
      have : (z * (⟨0, 1⟩ : GaussInt)).im = z.re := by
        show z.re * 1 + z.im * 0 = z.re
        rw [Int.mul_one, Int.mul_zero, Int.add_zero]
      rw [← this]
      exact hi
    obtain ⟨a, ha⟩ := hzre
    obtain ⟨b, hb⟩ := hzim
    refine ⟨⟨a, b⟩, ?_⟩
    cases z with | mk zr zi =>
    dsimp only at ha hb
    refine congrArg₂ GaussInt.mk ?_ ?_
    · show zr = a * (f : Int) - b * 0
      rw [Int.mul_zero, Int.sub_zero, Int.mul_comm, ha]
    · show zi = a * 0 + b * (f : Int)
      rw [Int.mul_zero, Int.zero_add, Int.mul_comm, hb]
  · rintro ⟨w, rfl⟩ r
    refine ⟨(w * r).im, ?_⟩
    have hmul : (w * (⟨(f : Int), 0⟩ : GaussInt)) * r = (w * r) * ⟨(f : Int), 0⟩ := by
      rw [mul_assoc, mul_comm (⟨(f : Int), 0⟩ : GaussInt) r, ← mul_assoc]
    rw [hmul]
    show (w * r).re * 0 + (w * r).im * (f : Int) = (f : Int) * (w * r).im
    rw [Int.mul_zero, Int.zero_add, Int.mul_comm]

private theorem gaussOrder_unit_orbit_iff (f : Nat) (z : GaussInt) :
    (∃ u : GaussIntˣ, (u : GaussInt) * z ∈ gaussOrder f) ↔
      ((f : Int) ∣ z.re ∨ (f : Int) ∣ z.im) := by
  constructor
  · rintro ⟨u, hu⟩
    rcases gaussInt_unit_cases u with h | h | h | h
    · right
      rw [h] at hu
      have him : ((⟨1, 0⟩ : GaussInt) * z).im = z.im := by
        show 1 * z.im + 0 * z.re = z.im
        rw [Int.one_mul, Int.zero_mul, Int.add_zero]
      rwa [← him]
    · right
      rw [h] at hu
      have him : ((⟨-1, 0⟩ : GaussInt) * z).im = -z.im := by
        show (-1) * z.im + 0 * z.re = -z.im
        rw [Int.neg_mul, Int.one_mul, Int.zero_mul, Int.add_zero]
      have hneg : (f : Int) ∣ -z.im := by rwa [← him]
      obtain ⟨k, hk⟩ := hneg
      exact ⟨-k, by rw [Int.mul_neg]; omega⟩
    · left
      rw [h] at hu
      have him : ((⟨0, 1⟩ : GaussInt) * z).im = z.re := by
        show 0 * z.im + 1 * z.re = z.re
        rw [Int.zero_mul, Int.one_mul, Int.zero_add]
      rwa [← him]
    · left
      rw [h] at hu
      have him : ((⟨0, -1⟩ : GaussInt) * z).im = -z.re := by
        show 0 * z.im + (-1) * z.re = -z.re
        rw [Int.zero_mul, Int.neg_mul, Int.one_mul, Int.zero_add]
      have hneg : (f : Int) ∣ -z.re := by rwa [← him]
      obtain ⟨k, hk⟩ := hneg
      exact ⟨-k, by rw [Int.mul_neg]; omega⟩
  · rintro (hre | him)
    · refine ⟨gaussUnitI, ?_⟩
      show (0 : Int) * z.im + 1 * z.re ∈ {x : Int | (f : Int) ∣ x}
      rw [Int.zero_mul, Int.one_mul, Int.zero_add]
      exact hre
    · refine ⟨1, ?_⟩
      rw [Units.val_one, one_mul]
      exact him

private theorem gauss_isUnit_of_norm_bezout {f : Nat} {z : GaussInt} {c k : Int}
    (hbez : c * gaussNorm z - 1 = (f : Int) * k) :
    IsUnit (Ideal.Quotient.mk (orderConductor (gaussOrder f)) z) := by
  let w : GaussInt := ⟨c * z.re, -(c * z.im)⟩
  have hzw : z * w - 1 ∈ orderConductor (gaussOrder f) := by
    rw [orderConductor_gaussOrder f]
    refine ⟨⟨k, 0⟩, ?_⟩
    refine congrArg₂ GaussInt.mk ?_ ?_
    · show (z.re * (c * z.re) - z.im * (-(c * z.im))) - 1 = k * (f : Int) - 0 * 0
      rw [Int.mul_neg, Int.sub_neg, Int.mul_zero, Int.sub_zero]
      have h1 : z.re * (c * z.re) + z.im * (c * z.im) = c * gaussNorm z := by
        unfold gaussNorm
        rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm z.re c, Int.mul_assoc,
          ← Int.mul_assoc z.im c, Int.mul_comm z.im c, Int.mul_assoc]
      rw [h1, hbez, Int.mul_comm]
    · show (z.re * (-(c * z.im)) + z.im * (c * z.re)) - 0 = k * 0 + 0 * (f : Int)
      rw [Int.mul_neg, Int.sub_zero, Int.mul_zero, Int.zero_mul, Int.add_zero]
      have h1 : z.re * (c * z.im) = z.im * (c * z.re) := by
        rw [← Int.mul_assoc, Int.mul_comm z.re c, Int.mul_assoc, Int.mul_comm z.re z.im,
          ← Int.mul_assoc, Int.mul_comm c z.im, Int.mul_assoc]
      rw [h1, Int.add_left_neg]
  have hmk : Ideal.Quotient.mk (orderConductor (gaussOrder f)) z *
      Ideal.Quotient.mk (orderConductor (gaussOrder f)) w = 1 := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (orderConductor (gaussOrder f)))]
    exact Ideal.Quotient.eq.mpr hzw
  have hmk' : Ideal.Quotient.mk (orderConductor (gaussOrder f)) w *
      Ideal.Quotient.mk (orderConductor (gaussOrder f)) z = 1 := by
    rw [mul_comm]; exact hmk
  exact ⟨⟨Ideal.Quotient.mk (orderConductor (gaussOrder f)) z,
    Ideal.Quotient.mk (orderConductor (gaussOrder f)) w, hmk, hmk'⟩, rfl⟩

private theorem nat_bezout (a b : Nat) :
    ∃ x y : Int, (Nat.gcd a b : Int) = (a : Int) * x + (b : Int) * y := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb : b = 0
    · subst hb
      exact ⟨1, 0, by rw [Nat.gcd_zero_right, Int.mul_one, Int.mul_zero, Int.add_zero]⟩
    · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      obtain ⟨x, y, hxy⟩ := ih (a % b) hlt b
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      refine ⟨y, x - ((a / b : Nat) : Int) * y, ?_⟩
      rw [hgcd, hxy]
      have hmod : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by
        have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
        have hdivI : (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) = (a : Int) := by
          rw [← Int.natCast_mul, ← Int.natCast_add, hdiv]
        omega
      rw [hmod, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
      omega

private theorem gauss_isUnit_of_gcd_one {f : Nat} {z : GaussInt}
    (hgcd : Nat.gcd (gaussNorm z).natAbs f = 1) :
    IsUnit (Ideal.Quotient.mk (orderConductor (gaussOrder f)) z) := by
  have hnonneg : 0 ≤ gaussNorm z := Int.add_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  have hcast : ((gaussNorm z).natAbs : Int) = gaussNorm z := Int.natAbs_of_nonneg hnonneg
  obtain ⟨x, y, hxy⟩ := nat_bezout (gaussNorm z).natAbs f
  rw [hgcd, hcast] at hxy
  refine gauss_isUnit_of_norm_bezout (c := x) (k := -y) ?_
  rw [Int.mul_neg, Int.mul_comm x (gaussNorm z)]
  omega

private theorem gcd_odd_two_mul {a m : Nat} (ha : a % 2 = 1) (hd : ∀ d, d ∣ a → d ∣ m → d = 1) :
    Nat.gcd a (2 * m) = 1 := by
  set d := Nat.gcd a (2 * m)
  have hda : d ∣ a := Nat.gcd_dvd_left a (2 * m)
  have hd2m : d ∣ 2 * m := Nat.gcd_dvd_right a (2 * m)
  have hd_odd : d % 2 = 1 := by
    obtain ⟨k, hk⟩ := hda
    have hdk : (d * k) % 2 = 1 := by rw [← hk]; exact ha
    rw [Nat.mul_mod] at hdk
    by_cases hd0 : d % 2 = 0
    · rw [hd0, Nat.zero_mul] at hdk; omega
    · omega
  have hcop2 : Nat.Coprime d 2 := by
    rw [Nat.Coprime]
    have h1 : Nat.gcd d 2 ∣ 2 := Nat.gcd_dvd_right d 2
    have h2 : Nat.gcd d 2 ∣ d := Nat.gcd_dvd_left d 2
    have hne0 : Nat.gcd d 2 ≠ 0 := by
      intro h0
      have : d = 0 := by
        have := Nat.gcd_eq_zero_iff.mp h0
        exact this.1
      omega
    have hle : Nat.gcd d 2 ≤ 2 := Nat.le_of_dvd (by omega) h1
    by_cases h2eq : Nat.gcd d 2 = 2
    · rw [h2eq] at h2
      obtain ⟨k, hk⟩ := h2
      omega
    · omega
  have hdm : d ∣ m := hcop2.dvd_of_dvd_mul_left hd2m
  exact hd d hda hdm

private theorem gaussOrder_trivial_modulus_iff (f : Nat) (hf : 1 ≤ f) :
    IsDefiningModulus (gaussOrder f) (principalIdeal (1 : GaussInt)) ↔ (f = 1 ∨ f = 2) := by
  constructor
  · intro hdef
    by_cases h12 : f = 1 ∨ f = 2
    · exact h12
    · exfalso
      have hf3 : 3 ≤ f := by omega
      have hcrit : ∀ z : GaussInt,
          IsUnit (Ideal.Quotient.mk (orderConductor (gaussOrder f)) z) →
          (f : Int) ∣ z.re ∨ (f : Int) ∣ z.im := fun z hz =>
        (gaussOrder_unit_orbit_iff f z).mp
          (((part2 GaussInt (gaussOrder f)).2.2.mp hdef) z hz)
      by_cases hodd : f % 2 = 1
      · let z : GaussInt := ⟨1, 1⟩
        have hnorm : (gaussNorm z).natAbs = 2 := rfl
        have hgcd : Nat.gcd (gaussNorm z).natAbs f = 1 := by
          rw [hnorm]
          have h1 : Nat.gcd 2 f ∣ 2 := Nat.gcd_dvd_left 2 f
          have h2 : Nat.gcd 2 f ∣ f := Nat.gcd_dvd_right 2 f
          have hle : Nat.gcd 2 f ≤ 2 := Nat.le_of_dvd (by omega) h1
          have hne0 : Nat.gcd 2 f ≠ 0 := by
            intro h0; exact (by omega : 2 ≠ 0) (Nat.gcd_eq_zero_iff.mp h0).1
          by_cases h2eq : Nat.gcd 2 f = 2
          · rw [h2eq] at h2; obtain ⟨k, hk⟩ := h2; omega
          · omega
        have hor := hcrit z (gauss_isUnit_of_gcd_one hgcd)
        rcases hor with ⟨k, hk⟩ | ⟨k, hk⟩
        · dsimp only [z] at hk
          have : (f : Int) * k = 1 := hk.symm
          by_cases hk0 : k ≤ 0
          · have : (f : Int) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0
            omega
          · have : (f : Int) * 1 ≤ (f : Int) * k :=
              Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            rw [Int.mul_one] at this; omega
        · dsimp only [z] at hk
          have : (f : Int) * k = 1 := hk.symm
          by_cases hk0 : k ≤ 0
          · have : (f : Int) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0
            omega
          · have : (f : Int) * 1 ≤ (f : Int) * k :=
              Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            rw [Int.mul_one] at this; omega
      · by_cases hmod4 : f % 4 = 0
        · let m : Nat := f / 2
          have hfm : f = 2 * m := by omega
          have hm2 : 2 ≤ m := by omega
          have hmeven : m % 2 = 0 := by omega
          let z : GaussInt := ⟨1, (m : Int)⟩
          have hnorm : (gaussNorm z).natAbs = 1 + m * m := by
            show (1 * 1 + (m : Int) * (m : Int)).natAbs = 1 + m * m
            have : (1 : Int) * 1 + (m : Int) * (m : Int) = ((1 + m * m : Nat) : Int) := by
              rw [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.one_mul]
            rw [this, Int.natAbs_natCast]
          have hgcd : Nat.gcd (gaussNorm z).natAbs f = 1 := by
            rw [hnorm, hfm]
            refine gcd_odd_two_mul ?_ ?_
            · obtain ⟨t, ht⟩ : ∃ t, m = 2 * t := ⟨m / 2, by omega⟩
              rw [ht]
              have : 1 + 2 * t * (2 * t) = 2 * (2 * t * t) + 1 := by
                rw [Nat.mul_assoc, ← Nat.mul_assoc t 2 t, Nat.mul_comm t 2,
                  Nat.mul_assoc, ← Nat.mul_assoc 2 2, Nat.add_comm]
              omega
            · intro d hda hdm
              have hdmm : d ∣ m * m := Nat.dvd_mul_right_of_dvd hdm m
              have hd1 : d ∣ 1 := (Nat.dvd_add_iff_left hdmm).mpr hda
              exact Nat.eq_one_of_dvd_one hd1
          have hor := hcrit z (gauss_isUnit_of_gcd_one hgcd)
          rcases hor with ⟨k, hk⟩ | ⟨k, hk⟩
          · dsimp only [z] at hk
            by_cases hk0 : k ≤ 0
            · have : (f : Int) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0
              omega
            · have : (f : Int) * 1 ≤ (f : Int) * k :=
                Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
              rw [Int.mul_one] at this; omega
          · dsimp only [z] at hk
            by_cases hk0 : k ≤ 0
            · have : (f : Int) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0
              omega
            · have : (f : Int) * 1 ≤ (f : Int) * k :=
                Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
              rw [Int.mul_one] at this; omega
        · let m : Nat := f / 2
          have hfm : f = 2 * m := by omega
          have hm3 : 3 ≤ m := by omega
          have hmodd : m % 2 = 1 := by omega
          let z : GaussInt := ⟨2, (m : Int)⟩
          have hnorm : (gaussNorm z).natAbs = 4 + m * m := by
            show (2 * 2 + (m : Int) * (m : Int)).natAbs = 4 + m * m
            have : (2 : Int) * 2 + (m : Int) * (m : Int) = ((4 + m * m : Nat) : Int) := by
              rw [Int.natCast_add, Int.natCast_mul]; rfl
            rw [this, Int.natAbs_natCast]
          have hgcd : Nat.gcd (gaussNorm z).natAbs f = 1 := by
            rw [hnorm, hfm]
            refine gcd_odd_two_mul ?_ ?_
            · obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
              rw [ht]
              have : 4 + (2 * t + 1) * (2 * t + 1) = 2 * (2 + 2 * t * t + 2 * t) + 1 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
                have h2t : 2 * t * (2 * t) = 2 * (2 * t * t) := by
                  rw [Nat.mul_assoc, ← Nat.mul_assoc t 2 t, Nat.mul_comm t 2,
                    Nat.mul_assoc, ← Nat.mul_assoc 2 2]
                omega
              omega
            · intro d hda hdm
              have hdmm : d ∣ m * m := Nat.dvd_mul_right_of_dvd hdm m
              have hd4 : d ∣ 4 := (Nat.dvd_add_iff_left hdmm).mpr hda
              have hd_odd : d % 2 = 1 := by
                obtain ⟨k, hk⟩ := hdm
                have : (d * k) % 2 = 1 := by rw [← hk]; exact hmodd
                rw [Nat.mul_mod] at this
                by_cases hd0 : d % 2 = 0
                · rw [hd0, Nat.zero_mul] at this; omega
                · omega
              have hle : d ≤ 4 := Nat.le_of_dvd (by omega) hd4
              by_cases hd3 : d = 3
              · rw [hd3] at hd4; obtain ⟨k, hk⟩ := hd4; omega
              · omega
          have hor := hcrit z (gauss_isUnit_of_gcd_one hgcd)
          rcases hor with ⟨k, hk⟩ | ⟨k, hk⟩
          · dsimp only [z] at hk
            by_cases hk0 : k ≤ 0
            · have : (f : Int) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0
              omega
            · have : (f : Int) * 1 ≤ (f : Int) * k :=
                Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
              rw [Int.mul_one] at this; omega
          · dsimp only [z] at hk
            by_cases hk0 : k ≤ 0
            · have : (f : Int) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0
              omega
            · have : (f : Int) * 1 ≤ (f : Int) * k :=
                Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
              rw [Int.mul_one] at this; omega
  · rintro (rfl | rfl)
    · intro z _ _
      exact ⟨1, by rw [Units.val_one, one_mul]; exact ⟨z.im, (Int.one_mul z.im).symm⟩⟩
    · intro z hcop _
      rw [gaussOrder_unit_orbit_iff 2 z]
      obtain ⟨u, hu⟩ := hcop
      obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (I := orderConductor (gaussOrder 2)) (u⁻¹ : _)
      have hzw1 : Ideal.Quotient.mk (orderConductor (gaussOrder 2)) (z * w) = 1 := by
        rw [map_mul, ← hu, hw, Units.mul_inv]
      have hmem : z * w - 1 ∈ principalIdeal (⟨(2 : Nat), 0⟩ : GaussInt) := by
        rw [← orderConductor_gaussOrder 2]
        apply Ideal.Quotient.eq.mp
        rw [hzw1, map_one]
      obtain ⟨q, hq⟩ := hmem
      have hre : (z.re * w.re - z.im * w.im) - 1 = q.re * 2 := by
        have h := congrArg GaussInt.re hq
        change (z.re * w.re - z.im * w.im) - 1 = q.re * 2 - q.im * 0 at h
        rw [Int.mul_zero, Int.sub_zero] at h
        exact h
      have him : z.re * w.im + z.im * w.re = q.im * 2 := by
        have h := congrArg GaussInt.im hq
        change (z.re * w.im + z.im * w.re) - 0 = q.re * 0 + q.im * 2 at h
        rw [Int.sub_zero, Int.mul_zero, Int.zero_add] at h
        exact h
      by_cases hre2 : (2 : Int) ∣ z.re
      · exact Or.inl hre2
      · by_cases him2 : (2 : Int) ∣ z.im
        · exact Or.inr him2
        · exfalso
          have hzr : z.re % 2 = 1 := by
            have : ¬ (z.re % 2 = 0) := fun h => hre2 ⟨z.re / 2, by omega⟩
            omega
          have hzi : z.im % 2 = 1 := by
            have : ¬ (z.im % 2 = 0) := fun h => him2 ⟨z.im / 2, by omega⟩
            omega
          have ha : z.re = 2 * (z.re / 2) + 1 := by omega
          have hb : z.im = 2 * (z.im / 2) + 1 := by omega
          rw [ha, hb] at hre him
          rw [Int.add_mul, Int.one_mul, Int.add_mul, Int.one_mul] at hre him
          rw [Int.mul_assoc, Int.mul_assoc] at hre him
          omega

/-! ## 4. Strict Divisibility at `f = 2` vs. Exact Equality at `f = 3` -/

private theorem principalIdeal_three_maximal :
    IsMaximalIdeal (principalIdeal (⟨3, 0⟩ : GaussInt)) := by
  constructor
  · intro heq
    have h1 : (1 : GaussInt) ∈ principalIdeal (⟨3, 0⟩ : GaussInt) := by
      rw [heq]; exact ⟨1, (mul_one 1).symm⟩
    obtain ⟨q, hq⟩ := h1
    have hre := congrArg GaussInt.re hq
    show False
    have h0 : q.im * (0 : Int) = 0 := Int.mul_zero q.im
    change (1 : Int) = q.re * 3 - q.im * 0 at hre
    omega
  · intro J hle
    by_cases hsub : ∀ z ∈ J, z ∈ principalIdeal (⟨3, 0⟩ : GaussInt)
    · left
      apply SetLike.ext
      intro z
      exact ⟨hsub z, fun hz => hle hz⟩
    · right
      have hex : ∃ z ∈ J, z ∉ principalIdeal (⟨3, 0⟩ : GaussInt) := by
        by_contra h
        exact hsub (fun z hz => by by_contra hnz; exact h ⟨z, hz, hnz⟩)
      obtain ⟨z, hzJ, hzn3⟩ := hex
      have hnotboth : ¬ ((3 : Int) ∣ z.re ∧ (3 : Int) ∣ z.im) := by
        rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        apply hzn3
        refine ⟨⟨a, b⟩, ?_⟩
        cases z with | mk zr zi =>
        dsimp only at ha hb
        refine congrArg₂ GaussInt.mk ?_ ?_
        · show zr = a * 3 - b * 0; rw [Int.mul_zero, Int.sub_zero, Int.mul_comm, ha]
        · show zi = a * 0 + b * 3; rw [Int.mul_zero, Int.zero_add, Int.mul_comm, hb]
      have hnorm_ndiv : ¬ ((3 : Int) ∣ gaussNorm z) := by
        rintro ⟨t, ht⟩
        apply hnotboth
        have hr_rng : z.re % 3 = 0 ∨ z.re % 3 = 1 ∨ z.re % 3 = 2 := by omega
        have hi_rng : z.im % 3 = 0 ∨ z.im % 3 = 1 ∨ z.im % 3 = 2 := by omega
        have hsq : ∀ (a : Int), (a * a) % 3 = ((a % 3) * (a % 3)) % 3 := by
          intro a
          have ha : a = 3 * (a / 3) + a % 3 := by omega
          conv_lhs => rw [ha]
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc,
            ← Int.mul_assoc (a % 3) 3 (a / 3), Int.mul_comm (a % 3) 3, Int.mul_assoc]
          omega
        have hgn : (z.re * z.re + z.im * z.im) % 3 = 0 := by
          unfold gaussNorm at ht; rw [ht]; omega
        have hmod : ((z.re % 3) * (z.re % 3) + (z.im % 3) * (z.im % 3)) % 3 = 0 := by
          have hr1 := hsq z.re
          have hi1 := hsq z.im
          omega
        rcases hr_rng with hr | hr | hr <;> rcases hi_rng with hi | hi | hi <;>
          rw [hr, hi] at hmod
        all_goals omega
      have hmod12 : gaussNorm z % 3 = 1 ∨ gaussNorm z % 3 = 2 := by
        have : ¬ (gaussNorm z % 3 = 0) := fun h => hnorm_ndiv ⟨gaussNorm z / 3, by omega⟩
        omega
      have h1J : (1 : GaussInt) ∈ J := by
        rcases hmod12 with h1 | h2
        · let k : Int := gaussNorm z / 3
          have hk : gaussNorm z - 1 = k * 3 := by omega
          have hzw : (⟨z.re, -z.im⟩ : GaussInt) * z = ⟨gaussNorm z, 0⟩ := by
            refine congrArg₂ GaussInt.mk ?_ ?_
            · show z.re * z.re - (-z.im) * z.im = z.re * z.re + z.im * z.im
              rw [Int.neg_mul, Int.sub_neg]
            · show z.re * z.im + (-z.im) * z.re = 0
              rw [Int.neg_mul, Int.mul_comm z.im z.re, Int.add_right_neg]
          have hmem1 : (⟨gaussNorm z, 0⟩ : GaussInt) ∈ J := by
            rw [← hzw]; exact J.smul_mem ⟨z.re, -z.im⟩ hzJ
          have hmem2 : (⟨k * 3, 0⟩ : GaussInt) ∈ J := by
            apply hle
            refine ⟨⟨k, 0⟩, ?_⟩
            refine congrArg₂ GaussInt.mk ?_ ?_
            · show k * 3 = k * 3 - 0 * 0; rw [Int.mul_zero, Int.sub_zero]
            · show (0 : Int) = k * 0 + 0 * 3; rw [Int.mul_zero, Int.zero_mul, Int.add_zero]
          have hsub1 : (⟨gaussNorm z, 0⟩ : GaussInt) - ⟨k * 3, 0⟩ = 1 := by
            refine congrArg₂ GaussInt.mk ?_ ?_
            · show gaussNorm z - k * 3 = 1; omega
            · show (0 : Int) - 0 = 0; rfl
          rw [← hsub1]
          exact J.sub_mem hmem1 hmem2
        · let k : Int := (2 * gaussNorm z) / 3
          have hk : 2 * gaussNorm z - 1 = k * 3 := by omega
          have hzw : (⟨2 * z.re, -(2 * z.im)⟩ : GaussInt) * z = ⟨2 * gaussNorm z, 0⟩ := by
            refine congrArg₂ GaussInt.mk ?_ ?_
            · show 2 * z.re * z.re - (-(2 * z.im)) * z.im = 2 * (z.re * z.re + z.im * z.im)
              rw [Int.neg_mul, Int.sub_neg, Int.mul_add, Int.mul_assoc, Int.mul_assoc]
            · show 2 * z.re * z.im + (-(2 * z.im)) * z.re = 0
              rw [Int.neg_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_comm z.im z.re, Int.add_right_neg]
          have hmem1 : (⟨2 * gaussNorm z, 0⟩ : GaussInt) ∈ J := by
            rw [← hzw]; exact J.smul_mem ⟨2 * z.re, -(2 * z.im)⟩ hzJ
          have hmem2 : (⟨k * 3, 0⟩ : GaussInt) ∈ J := by
            apply hle
            refine ⟨⟨k, 0⟩, ?_⟩
            refine congrArg₂ GaussInt.mk ?_ ?_
            · show k * 3 = k * 3 - 0 * 0; rw [Int.mul_zero, Int.sub_zero]
            · show (0 : Int) = k * 0 + 0 * 3; rw [Int.mul_zero, Int.zero_mul, Int.add_zero]
          have hsub1 : (⟨2 * gaussNorm z, 0⟩ : GaussInt) - ⟨k * 3, 0⟩ = 1 := by
            refine congrArg₂ GaussInt.mk ?_ ?_
            · show 2 * gaussNorm z - k * 3 = 1; omega
            · show (0 : Int) - 0 = 0; rfl
          rw [← hsub1]
          exact J.sub_mem hmem1 hmem2
      apply SetLike.ext
      intro r
      constructor
      · intro _; exact ⟨r, (mul_one r).symm⟩
      · intro _
        have := J.smul_mem r h1J
        rwa [smul_eq_mul, mul_one] at this

private theorem main_proof : type_of% @OMA.S_mo_217902.main := by
  refine ⟨part1, part2, ?_, ?_, ?_⟩
  · intro f hf
    exact ⟨orderConductor_gaussOrder f, gaussOrder_unit_orbit_iff f,
      gaussOrder_trivial_modulus_iff f hf⟩
  · refine ⟨?_, (gaussOrder_trivial_modulus_iff 2 (by omega)).mpr (Or.inr rfl)⟩
    intro heq
    have h1 : (1 : GaussInt) ∈ orderConductor (gaussOrder 2) := by
      rw [heq]; exact ⟨1, (mul_one 1).symm⟩
    rw [orderConductor_gaussOrder 2] at h1
    obtain ⟨q, hq⟩ := h1
    have hre := congrArg GaussInt.re hq
    have h0 : q.im * (0 : Int) = 0 := Int.mul_zero q.im
    change (1 : Int) = q.re * 2 - q.im * 0 at hre
    omega
  · refine ⟨principalIdeal_three_maximal, fun M hM => ?_⟩
    constructor
    · intro hdef
      have hM' : principalIdeal (⟨3, 0⟩ : GaussInt) ≤ M := by
        have h3eq : orderConductor (gaussOrder 3) = principalIdeal (⟨3, 0⟩ : GaussInt) :=
          orderConductor_gaussOrder 3
        rwa [← h3eq]
      rcases principalIdeal_three_maximal.2 M hM' with h3 | h1
      · rw [h3, orderConductor_gaussOrder 3]; rfl
      · exfalso
        rw [h1] at hdef
        have h12 := (gaussOrder_trivial_modulus_iff 3 (by omega)).mp hdef
        omega
    · intro hEq
      rw [hEq]
      exact (part2 GaussInt (gaussOrder 3)).1

end OMA.P_mo_217902

theorem OMA.solution : type_of% @OMA.S_mo_217902.main := OMA.P_mo_217902.main_proof
