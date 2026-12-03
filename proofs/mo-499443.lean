import OMAStatements.S_mo_499443
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace OMA.P_mo_499443

open OMA.S_mo_499443

private lemma nilpotencyClass_neg {R : Type} [CommRing R] (r : R) :
    nilpotencyClass (-r) = nilpotencyClass r := by
  have hpow : ∀ n : ℕ, (-r) ^ n = 0 ↔ r ^ n = 0 := by
    intro n
    rw [neg_pow]
    constructor
    · intro h
      have := congrArg (fun x => (-1 : R) ^ n * x) h
      simp only [mul_zero, ← mul_assoc, ← mul_pow] at this
      simpa using this
    · intro h; simp [h]
  simp only [nilpotencyClass, hpow]

private lemma isNilpotent_neg_iff {R : Type} [CommRing R] (r : R) :
    IsNilpotent (-r) ↔ IsNilpotent r := by
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by
      rw [neg_pow] at hn
      have := congrArg (fun x => (-1 : R) ^ n * x) hn
      simp only [mul_zero, ← mul_assoc, ← mul_pow] at this
      simpa using this⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [neg_pow, hn, mul_zero]⟩

private lemma add_pow_nilp {R : Type} [CommRing R] {a b : R} {m n : ℕ}
    (ha : a ^ m = 0) (hb : b ^ n = 0) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (a + b) ^ (m + n - 1) = 0 := by
  rw [add_pow]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_range] at hk
  by_cases hkm : m ≤ k
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    rw [pow_add, ha, zero_mul, zero_mul, zero_mul]
  · have hkn : n ≤ m + n - 1 - k := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn
    rw [hd, pow_add, hb, zero_mul, mul_zero, zero_mul]

theorem solution :
    ∀ (R : Type) [CommRing R],
      (∀ x y : R, de x y = 0 ↔ x = y) ∧ (∀ x y : R, de x y = de y x) ∧
        ∀ x y z : R, de x z ≤ de x y + de y z := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold de deg
    by_cases hsub : Subsingleton R
    · constructor
      · intro _; exact Subsingleton.elim x y
      · intro hxy
        subst hxy
        have h0 : IsNilpotent (x - x) := by simp
        rw [if_pos h0]
        have hnc : nilpotencyClass (x - x) ≤ 1 :=
          Nat.sInf_le (by simp : (x - x) ^ 1 = 0)
        have hnc' : (nilpotencyClass (x - x) : ℕ∞) ≤ 1 := Nat.cast_le.mpr hnc
        exact tsub_eq_zero_of_le hnc'
    · rw [not_subsingleton_iff_nontrivial] at hsub
      constructor
      · intro h
        by_cases hnil : IsNilpotent (x - y)
        · rw [if_pos hnil] at h
          have hle : (nilpotencyClass (x - y) : ℕ∞) ≤ 1 := tsub_eq_zero_iff_le.mp h
          have hle' : nilpotencyClass (x - y) ≤ 1 := Nat.cast_le.mp hle
          have hpow1 : (x - y) ^ 1 = 0 := by
            have hpow := pow_nilpotencyClass hnil
            have hcases : nilpotencyClass (x - y) = 0 ∨ nilpotencyClass (x - y) = 1 := by omega
            rcases hcases with hnc | hnc
            · rw [hnc, pow_zero] at hpow
              exact absurd hpow one_ne_zero
            · simpa [hnc] using hpow
          rw [pow_one, sub_eq_zero] at hpow1
          exact hpow1
        · rw [if_neg hnil] at h
          simp at h
      · intro hxy
        subst hxy
        have h0 : IsNilpotent (x - x) := by simp
        rw [if_pos h0]
        have hnc : nilpotencyClass (x - x) ≤ 1 :=
          Nat.sInf_le (by simp : (x - x) ^ 1 = 0)
        exact tsub_eq_zero_of_le (Nat.cast_le.mpr hnc)
  · intro x y
    unfold de deg
    have hneg : y - x = -(x - y) := (neg_sub x y).symm
    rw [hneg, isNilpotent_neg_iff, nilpotencyClass_neg]
  · intro x y z
    unfold de deg
    by_cases hsub : Subsingleton R
    · have hxy : x = y := Subsingleton.elim x y
      have hyz : y = z := Subsingleton.elim y z
      subst hxy; subst hyz
      simp
    · rw [not_subsingleton_iff_nontrivial] at hsub
      by_cases h1 : IsNilpotent (x - y)
      · by_cases h2 : IsNilpotent (y - z)
        · have hm1 : 1 ≤ nilpotencyClass (x - y) := by
            by_contra h
            have h0 : nilpotencyClass (x - y) = 0 := by omega
            have hpow := pow_nilpotencyClass h1
            rw [h0, pow_zero] at hpow
            exact one_ne_zero hpow
          have hn1 : 1 ≤ nilpotencyClass (y - z) := by
            by_contra h
            have h0 : nilpotencyClass (y - z) = 0 := by omega
            have hpow := pow_nilpotencyClass h2
            rw [h0, pow_zero] at hpow
            exact one_ne_zero hpow
          have hpow : (x - z) ^ (nilpotencyClass (x - y) + nilpotencyClass (y - z) - 1) = 0 := by
            have heq : x - z = (x - y) + (y - z) := by ring
            rw [heq]
            exact add_pow_nilp (pow_nilpotencyClass h1) (pow_nilpotencyClass h2) hm1 hn1
          have h12 : IsNilpotent (x - z) := ⟨_, hpow⟩
          rw [if_pos h12, if_pos h1, if_pos h2]
          have hle : nilpotencyClass (x - z) ≤ nilpotencyClass (x - y) + nilpotencyClass (y - z) - 1 :=
            Nat.sInf_le hpow
          have hnat : nilpotencyClass (x - z) - 1 ≤
              (nilpotencyClass (x - y) - 1) + (nilpotencyClass (y - z) - 1) := by omega
          rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ← ENat.natCast_sub, ← ENat.natCast_sub,
            ← ENat.natCast_sub, ← Nat.cast_add]
          exact Nat.cast_le.mpr hnat
        · rw [if_neg h2]
          simp
      · rw [if_neg h1]
        simp

end OMA.P_mo_499443

theorem OMA.solution : type_of% @OMA.S_mo_499443.main :=
  OMA.P_mo_499443.solution
