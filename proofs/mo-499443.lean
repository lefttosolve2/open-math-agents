import OMAStatements.S_mo_499443
import Mathlib

theorem opus43_degle {R : Type} [CommRing R] (r : R) (k : ℕ) (h : r ^ k = 0) :
    OMA.S_mo_499443.deg r ≤ k := by
  have hn : IsNilpotent r := ⟨k, h⟩
  rw [OMA.S_mo_499443.deg, if_pos hn]
  exact Nat.cast_le.mpr (Nat.sInf_le h)

theorem opus43_pow {R : Type} [CommRing R] (r : R) (k : ℕ) (h : OMA.S_mo_499443.deg r ≤ k) :
    r ^ k = 0 := by
  unfold OMA.S_mo_499443.deg at h
  split_ifs at h with hn
  · exact pow_eq_zero_of_le (Nat.cast_le.mp h) (pow_nilpotencyClass hn)
  · exact absurd h (by simp)

theorem opus43_deg_neg {R : Type} [CommRing R] (r : R) :
    OMA.S_mo_499443.deg (-r) = OMA.S_mo_499443.deg r := by
  have hk : ∀ k : ℕ, (-r) ^ k = 0 ↔ r ^ k = 0 := fun k => by
    rw [neg_pow]; exact (isUnit_neg_one.pow k).mul_right_eq_zero
  have hc : nilpotencyClass (-r) = nilpotencyClass r := by
    unfold nilpotencyClass
    congr 1
    ext k
    exact hk k
  have hn : IsNilpotent (-r) ↔ IsNilpotent r := by
    constructor
    · rintro ⟨k, h⟩; exact ⟨k, (hk k).mp h⟩
    · rintro ⟨k, h⟩; exact ⟨k, (hk k).mpr h⟩
  unfold OMA.S_mo_499443.deg
  by_cases h : IsNilpotent r
  · rw [if_pos h, if_pos (hn.mpr h), hc]
  · rw [if_neg h, if_neg (fun h' => h (hn.mp h'))]

theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold OMA.S_mo_499443.de
    rw [tsub_eq_zero_iff_le]
    constructor
    · intro h
      have := opus43_pow (x - y) 1 (by exact_mod_cast h)
      rw [pow_one] at this
      exact sub_eq_zero.mp this
    · intro h
      have := opus43_degle (x - y) 1 (by rw [h, sub_self, pow_one])
      exact_mod_cast this
  · intro x y
    unfold OMA.S_mo_499443.de
    rw [show x - y = -(y - x) by ring, opus43_deg_neg]
  · intro x y z
    unfold OMA.S_mo_499443.de
    by_cases h1 : IsNilpotent (x - y)
    · by_cases h2 : IsNilpotent (y - z)
      · have hxy := pow_nilpotencyClass h1
        have hyz := pow_nilpotencyClass h2
        set m := nilpotencyClass (x - y)
        set n := nilpotencyClass (y - z)
        have hxz : (x - z) ^ (m + n - 1) = 0 := by
          rw [show x - z = (x - y) + (y - z) by ring]
          exact (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hxy hyz (by omega)
        have hd := opus43_degle (x - z) (m + n - 1) hxz
        have e1 : OMA.S_mo_499443.deg (x - y) = m := by
          rw [OMA.S_mo_499443.deg, if_pos h1]
        have e2 : OMA.S_mo_499443.deg (y - z) = n := by
          rw [OMA.S_mo_499443.deg, if_pos h2]
        rw [e1, e2]
        calc OMA.S_mo_499443.deg (x - z) - 1 ≤ ((m + n - 1 : ℕ) : ℕ∞) - 1 := tsub_le_tsub_right hd 1
          _ = (((m + n - 1 - 1 : ℕ)) : ℕ∞) := by rw [← ENat.coe_one, ← ENat.coe_sub]
          _ ≤ (((m - 1) + (n - 1) : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
          _ = ((m : ℕ∞) - 1) + ((n : ℕ∞) - 1) := by
            rw [Nat.cast_add, ENat.coe_sub, ENat.coe_sub, ENat.coe_one]
      · have : OMA.S_mo_499443.deg (y - z) = ⊤ := by rw [OMA.S_mo_499443.deg, if_neg h2]
        rw [this]
        simp
    · have : OMA.S_mo_499443.deg (x - y) = ⊤ := by rw [OMA.S_mo_499443.deg, if_neg h1]
      rw [this]
      simp
