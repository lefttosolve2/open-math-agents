import OMAStatements.S_mo_499443
import Mathlib

open OMA.S_mo_499443 in
theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  have hk : ∀ (r : R) (k : ℕ), (-r) ^ k = 0 ↔ r ^ k = 0 := by
    intro r k
    rcases Nat.even_or_odd k with h | h
    · rw [h.neg_pow]
    · rw [h.neg_pow, neg_eq_zero]
  have hdegneg : ∀ r : R, deg (-r) = deg r := by
    intro r
    have hn : IsNilpotent (-r) ↔ IsNilpotent r :=
      ⟨fun ⟨k, h⟩ => ⟨k, (hk r k).1 h⟩, fun ⟨k, h⟩ => ⟨k, (hk r k).2 h⟩⟩
    have hc : nilpotencyClass (-r) = nilpotencyClass r := by
      unfold nilpotencyClass
      congr 1
      ext k
      exact hk r k
    unfold deg
    by_cases h : IsNilpotent r
    · rw [if_pos (hn.2 h), if_pos h, hc]
    · rw [if_neg (fun h' => h (hn.1 h')), if_neg h]
  have hle : ∀ (r : R) (k : ℕ), r ^ k = 0 → nilpotencyClass r ≤ k := fun r k h => Nat.sInf_le h
  have hzero : ∀ r : R, deg r ≤ 1 ↔ r = 0 := by
    intro r
    constructor
    · intro h
      unfold deg at h
      by_cases hn : IsNilpotent r
      · rw [if_pos hn] at h
        have h1 : nilpotencyClass r ≤ 1 := by exact_mod_cast h
        have hp := pow_nilpotencyClass hn
        interval_cases hc : nilpotencyClass r
        · rw [pow_zero] at hp
          exact (subsingleton_of_zero_eq_one hp.symm).elim r 0
        · rwa [pow_one] at hp
      · rw [if_neg hn] at h
        exact absurd h (by simp)
    · rintro rfl
      unfold deg
      rw [if_pos IsNilpotent.zero]
      have := hle (0 : R) 1 (pow_one 0)
      exact_mod_cast this
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · unfold de
    rw [tsub_eq_zero_iff_le, hzero, sub_eq_zero]
  · unfold de
    rw [← neg_sub, hdegneg]
  · unfold de
    have hxz : x - z = (x - y) + (y - z) := by ring
    rw [hxz]
    set a := x - y
    set b := y - z
    by_cases ha : IsNilpotent a
    · by_cases hb : IsNilpotent b
      · have hab : (a + b) ^ (nilpotencyClass a + nilpotencyClass b - 1) = 0 :=
          (Commute.all a b).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (pow_nilpotencyClass ha)
            (pow_nilpotencyClass hb) (by omega)
        have habn : IsNilpotent (a + b) := ⟨_, hab⟩
        have hcl := hle _ _ hab
        unfold deg
        rw [if_pos ha, if_pos hb, if_pos habn]
        have e : ∀ k : ℕ, ((k : ℕ∞) - 1) = ((k - 1 : ℕ) : ℕ∞) := by
          intro k
          rw [ENat.coe_sub, Nat.cast_one]
        rw [e, e, e, ← Nat.cast_add, Nat.cast_le]
        omega
      · have : deg b = ⊤ := by unfold deg; rw [if_neg hb]
        rw [this]
        simp
    · have : deg a = ⊤ := by unfold deg; rw [if_neg ha]
      rw [this]
      simp
