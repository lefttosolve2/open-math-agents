import OMAStatements.S_mo_455180
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455180.main := by
  intro p hp
  constructor
  · rintro ⟨q, hsurj, hq⟩
    by_contra hp2
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
    have hinj : Function.Injective q := Finite.injective_iff_surjective.mpr hsurj
    obtain ⟨t1, ht1⟩ := hsurj 1
    obtain ⟨t2, ht2⟩ := hsurj (-1)
    have e : q (2 * t1) = q (2 * t2) := by
      rw [← hq, ← hq, ht1, ht2]; ring
    have := mul_left_cancel₀ h2 (hinj e)
    rw [this, ht2] at ht1
    apply h2
    linear_combination -ht1
  · rintro rfl
    refine ⟨fun t => t + 1, fun y => ⟨y - 1, by ring⟩, ?_⟩
    intro t
    fin_cases t <;> rfl
