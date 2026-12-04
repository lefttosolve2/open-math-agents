import OMAStatements.S_mo_499443
import Mathlib

open OMA.S_mo_499443

namespace OMA.P_mo_499443

theorem neg_pow_zero_iff {R : Type} [CommRing R] (r : R) (k : ℕ) : (-r) ^ k = 0 ↔ r ^ k = 0 := by
  rw [neg_pow]
  constructor
  · intro h
    have := congrArg ((-1 : R) ^ k * ·) h
    simpa [← mul_assoc, ← mul_pow] using this
  · intro h; simp [h]

theorem deg_neg {R : Type} [CommRing R] (r : R) : deg (-r) = deg r := by
  have h1 : IsNilpotent (-r) ↔ IsNilpotent r := by
    simp only [IsNilpotent, neg_pow_zero_iff]
  have h2 : nilpotencyClass (-r) = nilpotencyClass r := by
    simp only [nilpotencyClass, neg_pow_zero_iff]
  unfold deg
  by_cases h : IsNilpotent r
  · rw [if_pos (h1.2 h), if_pos h, h2]
  · rw [if_neg (fun h' => h (h1.1 h')), if_neg h]

theorem class_le {R : Type} [CommRing R] (r : R) (k : ℕ) (h : r ^ k = 0) : nilpotencyClass r ≤ k :=
  Nat.sInf_le h

end OMA.P_mo_499443

open OMA.P_mo_499443 in
theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · unfold de deg
    constructor
    · intro h
      split_ifs at h with hn
      · have hle : (nilpotencyClass (x - y) : ℕ∞) ≤ 1 := tsub_eq_zero_iff_le.1 h
        have hle' : nilpotencyClass (x - y) ≤ 1 := by exact_mod_cast hle
        have := pow_eq_zero_of_le hle' (pow_nilpotencyClass hn)
        rw [pow_one, sub_eq_zero] at this
        exact this
      · simp at h
    · intro h
      subst h
      rw [sub_self, if_pos IsNilpotent.zero]
      apply tsub_eq_zero_of_le
      exact_mod_cast class_le (0 : R) 1 (by simp)
  · unfold de
    rw [← neg_sub, deg_neg]
  · unfold de deg
    by_cases ha : IsNilpotent (x - y)
    · by_cases hb : IsNilpotent (y - z)
      · rw [if_pos ha, if_pos hb]
        set m := nilpotencyClass (x - y)
        set n := nilpotencyClass (y - z)
        have hsum : (x - z) ^ (m + n - 1) = 0 := by
          have := (Commute.all (x - y) (y - z)).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
            (pow_nilpotencyClass ha) (pow_nilpotencyClass hb) (by omega : m + n ≤ m + n - 1 + 1)
          rwa [sub_add_sub_cancel] at this
        have hc : IsNilpotent (x - z) := ⟨_, hsum⟩
        rw [if_pos hc]
        have hle := class_le _ _ hsum
        have : nilpotencyClass (x - z) - 1 ≤ (m - 1) + (n - 1) := by omega
        have e1 : ((nilpotencyClass (x - z) : ℕ∞) - 1) = ((nilpotencyClass (x - z) - 1 : ℕ) : ℕ∞) := by
          rw [ENat.natCast_sub, ENat.natCast_one]
        have e2 : ((m : ℕ∞) - 1) = ((m - 1 : ℕ) : ℕ∞) := by rw [ENat.natCast_sub, ENat.natCast_one]
        have e3 : ((n : ℕ∞) - 1) = ((n - 1 : ℕ) : ℕ∞) := by rw [ENat.natCast_sub, ENat.natCast_one]
        rw [e1, e2, e3]
        exact_mod_cast this
      · rw [if_neg hb]
        simp
    · rw [if_neg ha]
      simp
