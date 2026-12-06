import OMAStatements.S_mo_499443
import Mathlib

/-!
# Proof for MathOverflow 499443: Nilpotency metric `d_e` on a commutative ring

We prove `OMA.S_mo_499443.main`: for any commutative ring `R`, `de x y = deg (x - y) - 1`
satisfies definiteness (`de x y = 0 ↔ x = y`), symmetry (`de x y = de y x`), and the
triangle inequality (`de x z ≤ de x y + de y z`) in `ℕ∞` via `nilpotencyClass` and the
binomial expansion `(a + b) ^ (m + n - 1) = 0`.
-/

namespace OMA.P_mo_499443

open OMA.S_mo_499443

private lemma nilpotencyClass_le_of_pow_eq_zero {R : Type} [MonoidWithZero R] {x : R} {k : ℕ}
    (hx : x ^ k = 0) : nilpotencyClass x ≤ k :=
  Nat.sInf_le hx

private lemma enat_coe_sub_one (n : ℕ) : ((n - 1 : ℕ) : ℕ∞) = (n : ℕ∞) - 1 := by
  rw [← Nat.cast_one]
  exact ENat.natCast_sub n 1

private lemma nilpotencyClass_neg {R : Type} [CommRing R] (r : R) :
    nilpotencyClass (-r) = nilpotencyClass r := by
  unfold nilpotencyClass
  congr 1
  ext k
  change (-r) ^ k = 0 ↔ r ^ k = 0
  rw [neg_pow]
  constructor
  · intro h
    have h1 := congrArg ((-1 : R) ^ k * ·) h
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, mul_zero] at h1
    exact h1
  · intro h
    rw [h, mul_zero]

private lemma deg_neg {R : Type} [CommRing R] (r : R) : deg (-r) = deg r := by
  classical
  by_cases hr : IsNilpotent r
  · have hnr : IsNilpotent (-r) := hr.neg
    simp [deg, hr, hnr, nilpotencyClass_neg]
  · have hnr : ¬ IsNilpotent (-r) := fun h => hr (by simpa using h.neg)
    simp [deg, hr, hnr]

private lemma de_eq_zero_iff {R : Type} [CommRing R] (x y : R) : de x y = 0 ↔ x = y := by
  classical
  constructor
  · intro h
    rw [← sub_eq_zero]
    by_cases hr : IsNilpotent (x - y)
    · have hle : (nilpotencyClass (x - y) : ℕ∞) - 1 = 0 := by
        simpa [de, deg, hr] using h
      rw [← enat_coe_sub_one] at hle
      have hnat : nilpotencyClass (x - y) - 1 = 0 := by exact_mod_cast hle
      have hle1 : nilpotencyClass (x - y) ≤ 1 := by omega
      have hpow : (x - y) ^ nilpotencyClass (x - y) = 0 := pow_nilpotencyClass hr
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · have h10 : (1 : R) = 0 := by
          simpa [h0] using hpow
        have hsub : Subsingleton R := subsingleton_of_zero_eq_one h10.symm
        exact Subsingleton.elim (x - y) 0
      · simpa [h1] using hpow
    · simp [de, deg, hr] at h
  · rintro rfl
    rw [de, sub_self]
    have h0 : IsNilpotent (0 : R) := IsNilpotent.zero
    have hle : nilpotencyClass (0 : R) ≤ 1 := nilpotencyClass_le_of_pow_eq_zero (by simp)
    have hsub : nilpotencyClass (0 : R) - 1 = 0 := by omega
    simp only [deg, h0, ↓reduceIte]
    rw [← enat_coe_sub_one, hsub, Nat.cast_zero]

private lemma de_symm {R : Type} [CommRing R] (x y : R) : de x y = de y x := by
  rw [de, de, show y - x = -(x - y) by ring, deg_neg]

private lemma add_pow_sub_one_eq_zero {R : Type} [CommRing R] {a b : R} {m n : ℕ}
    (ham : a ^ m = 0) (hbn : b ^ n = 0) :
    (a + b) ^ (m + n - 1) = 0 := by
  rw [add_pow]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkle : k ≤ m + n - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hkm : m ≤ k
  · have ha : a ^ k = 0 := pow_eq_zero_of_le hkm ham
    rw [ha, zero_mul, zero_mul]
  · have hnk : n ≤ m + n - 1 - k := by omega
    have hb : b ^ (m + n - 1 - k) = 0 := pow_eq_zero_of_le hnk hbn
    rw [hb, mul_zero, zero_mul]

private lemma de_triangle {R : Type} [CommRing R] (x y z : R) :
    de x z ≤ de x y + de y z := by
  classical
  let a : R := x - y
  let b : R := y - z
  have hab : x - z = a + b := by dsimp [a, b]; ring
  rw [de, de, de, hab]
  change deg (a + b) - 1 ≤ deg a - 1 + (deg b - 1)
  by_cases ha : IsNilpotent a
  · by_cases hb : IsNilpotent b
    · have hab_nil : IsNilpotent (a + b) := (Commute.all a b).isNilpotent_add ha hb
      simp only [deg, ha, hb, hab_nil, ↓reduceIte]
      by_cases hsub : Subsingleton R
      · have heq : a + b = 0 := Subsingleton.elim _ _
        have hle0 : nilpotencyClass (a + b) ≤ 1 :=
          nilpotencyClass_le_of_pow_eq_zero (by simp [heq])
        have hz0 : nilpotencyClass (a + b) - 1 = 0 := by omega
        rw [← enat_coe_sub_one, hz0, Nat.cast_zero]
        exact zero_le
      · have hnt : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
        have hm1 : 1 ≤ nilpotencyClass a := by
          by_contra hlt
          have h0 : nilpotencyClass a = 0 := by omega
          have h10 : (1 : R) = 0 := by simpa [h0] using pow_nilpotencyClass ha
          exact zero_ne_one h10.symm
        have hn1 : 1 ≤ nilpotencyClass b := by
          by_contra hlt
          have h0 : nilpotencyClass b = 0 := by omega
          have h10 : (1 : R) = 0 := by simpa [h0] using pow_nilpotencyClass hb
          exact zero_ne_one h10.symm
        have hpow : (a + b) ^ (nilpotencyClass a + nilpotencyClass b - 1) = 0 :=
          add_pow_sub_one_eq_zero (pow_nilpotencyClass ha) (pow_nilpotencyClass hb)
        have hle : nilpotencyClass (a + b) ≤ nilpotencyClass a + nilpotencyClass b - 1 :=
          nilpotencyClass_le_of_pow_eq_zero hpow
        have hnat : nilpotencyClass (a + b) - 1 ≤
            (nilpotencyClass a - 1) + (nilpotencyClass b - 1) := by omega
        rw [← enat_coe_sub_one, ← enat_coe_sub_one, ← enat_coe_sub_one]
        exact_mod_cast hnat
    · simp [deg, hb]
  · simp [deg, ha]

private lemma main_body :
    ∀ (R : Type) [CommRing R],
      (∀ x y : R, de x y = 0 ↔ x = y) ∧ (∀ x y : R, de x y = de y x) ∧
        ∀ x y z : R, de x z ≤ de x y + de y z := fun _ _ =>
  ⟨de_eq_zero_iff, de_symm, de_triangle⟩

end OMA.P_mo_499443

theorem OMA.solution : type_of% @OMA.S_mo_499443.main :=
  OMA.P_mo_499443.main_body
