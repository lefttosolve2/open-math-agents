import OMAStatements.S_mo_499443
import Mathlib

-- Problem: A natural metric on commutative rings
-- Upstream: formal-conjectures statements/mo-499443.lean:0 (declaration OMA.S_mo_499443.main)
-- Credit: @rongou (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_499443

theorem mo499443_de_nil {R : Type} [CommRing R] {x y : R} (h : IsNilpotent (x - y)) :
    de x y = ((nilpotencyClass (x - y) - 1 : ℕ) : ℕ∞) := by
  unfold de deg
  rw [if_pos h]
  push_cast
  rfl

theorem mo499443_de_not_nil {R : Type} [CommRing R] {x y : R} (h : ¬ IsNilpotent (x - y)) :
    de x y = ⊤ := by
  unfold de deg
  rw [if_neg h]
  rfl

theorem mo499443_neg_pow_zero {R : Type} [CommRing R] (w : R) (k : ℕ) (h : w ^ k = 0) :
    (-w) ^ k = 0 := by
  rw [neg_pow, h, mul_zero]

theorem mo499443_class_neg {R : Type} [CommRing R] (w : R) :
    nilpotencyClass (-w) = nilpotencyClass w := by
  unfold nilpotencyClass
  congr 1
  ext k
  constructor
  · intro h
    have := mo499443_neg_pow_zero (-w) k h
    rwa [neg_neg] at this
  · intro h
    exact mo499443_neg_pow_zero w k h

theorem mo499443_de_symm {R : Type} [CommRing R] (x y : R) : de x y = de y x := by
  have e : x - y = -(y - x) := by ring
  by_cases h : IsNilpotent (y - x)
  · have h' : IsNilpotent (x - y) := by rw [e]; exact h.neg
    rw [mo499443_de_nil h, mo499443_de_nil h', e, mo499443_class_neg]
  · have h' : ¬ IsNilpotent (x - y) := by
      rw [e, isNilpotent_neg_iff]; exact h
    rw [mo499443_de_not_nil h, mo499443_de_not_nil h']

theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      by_cases hn : IsNilpotent (x - y)
      · rw [mo499443_de_nil hn] at h
        have h2 : nilpotencyClass (x - y) - 1 = 0 := by exact_mod_cast h
        have h3 : (x - y) ^ 1 = 0 :=
          pow_eq_zero_of_le (by omega) (pow_nilpotencyClass hn)
        rw [pow_one] at h3
        exact sub_eq_zero.mp h3
      · rw [mo499443_de_not_nil hn] at h
        exact absurd h (by simp)
    · rintro rfl
      have hn : IsNilpotent (x - x) := by
        rw [sub_self]; exact IsNilpotent.zero
      rw [mo499443_de_nil hn]
      have h1 : nilpotencyClass (x - x) ≤ 1 := by
        apply Nat.sInf_le
        show (x - x) ^ 1 = 0
        simp
      have h2 : nilpotencyClass (x - x) - 1 = 0 := by omega
      rw [h2]
      rfl
  · exact mo499443_de_symm
  · intro x y z
    by_cases hu : IsNilpotent (x - y)
    · by_cases hv : IsNilpotent (y - z)
      · have huv : IsNilpotent (x - z) := by
          have := (Commute.all (x - y) (y - z)).isNilpotent_add hu hv
          rwa [sub_add_sub_cancel] at this
        have key : nilpotencyClass (x - z) ≤
            nilpotencyClass (x - y) + nilpotencyClass (y - z) - 1 := by
          apply Nat.sInf_le
          have := (Commute.all (x - y) (y - z)).add_pow_add_eq_zero_of_pow_eq_zero
            (pow_nilpotencyClass hu) (pow_nilpotencyClass hv)
          rwa [sub_add_sub_cancel] at this
        rw [mo499443_de_nil hu, mo499443_de_nil hv, mo499443_de_nil huv]
        norm_cast
        omega
      · rw [mo499443_de_not_nil hv]; simp
    · rw [mo499443_de_not_nil hu]; simp
