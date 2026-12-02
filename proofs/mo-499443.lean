import OMAStatements.S_mo_499443
import Mathlib

open OMA.S_mo_499443

theorem OMA.class_le499443 {R : Type} [CommRing R] (r : R) (k : ℕ) (h : r ^ k = 0) :
    nilpotencyClass r ≤ k :=
  Nat.sInf_le h

theorem OMA.deg_neg499443 {R : Type} [CommRing R] (r : R) : deg (-r) = deg r := by
  have hset : {k : ℕ | (-r) ^ k = 0} = {k : ℕ | r ^ k = 0} := by
    ext k
    show (-r) ^ k = 0 ↔ r ^ k = 0
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_pow]
    · rw [hk.neg_pow, neg_eq_zero]
  have hcl : nilpotencyClass (-r) = nilpotencyClass r := by
    unfold nilpotencyClass
    rw [hset]
  unfold OMA.S_mo_499443.deg
  rw [hcl]
  by_cases h : IsNilpotent r
  · rw [if_pos h, if_pos h.neg]
  · have h' : ¬ IsNilpotent (-r) := fun h2 => h (by
      have h3 := h2.neg
      rwa [neg_neg] at h3)
    rw [if_neg h, if_neg h']

theorem OMA.zero499443 {R : Type} [CommRing R] (r : R) : deg r - 1 = 0 ↔ r = 0 := by
  rw [tsub_eq_zero_iff_le]
  unfold OMA.S_mo_499443.deg
  constructor
  · intro h
    by_cases hn : IsNilpotent r
    · rw [if_pos hn] at h
      have h1 : nilpotencyClass r ≤ 1 := by exact_mod_cast h
      have h3 := pow_eq_zero_of_le h1 (pow_nilpotencyClass hn)
      rwa [pow_one] at h3
    · rw [if_neg hn] at h
      exact absurd h (by simp)
  · rintro rfl
    rw [if_pos IsNilpotent.zero]
    have h1 : nilpotencyClass (0 : R) ≤ 1 := OMA.class_le499443 0 1 (by simp)
    exact_mod_cast h1

theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · unfold OMA.S_mo_499443.de
    rw [OMA.zero499443, sub_eq_zero]
  · unfold OMA.S_mo_499443.de
    rw [← OMA.deg_neg499443 (x - y), neg_sub]
  · unfold OMA.S_mo_499443.de
    have hsum : x - z = (x - y) + (y - z) := by ring
    by_cases ha : IsNilpotent (x - y)
    · by_cases hb : IsNilpotent (y - z)
      · have hk := (Commute.all (x - y) (y - z)).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
          (pow_nilpotencyClass ha) (pow_nilpotencyClass hb)
          (k := nilpotencyClass (x - y) + nilpotencyClass (y - z) - 1) (by omega)
        rw [← hsum] at hk
        have hc := OMA.class_le499443 _ _ hk
        have hn : IsNilpotent (x - z) := ⟨_, hk⟩
        unfold OMA.S_mo_499443.deg
        rw [if_pos ha, if_pos hb, if_pos hn]
        have h1 : nilpotencyClass (x - z) - 1
            ≤ (nilpotencyClass (x - y) - 1) + (nilpotencyClass (y - z) - 1) := by omega
        exact_mod_cast h1
      · have h1 : deg (y - z) = ⊤ := by
          unfold OMA.S_mo_499443.deg
          rw [if_neg hb]
        rw [h1, ENat.top_sub_one, add_top]
        exact le_top
    · have h1 : deg (x - y) = ⊤ := by
        unfold OMA.S_mo_499443.deg
        rw [if_neg ha]
      rw [h1, ENat.top_sub_one, top_add]
      exact le_top
