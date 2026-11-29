import OMAStatements.S_mo_146572
import Mathlib

/-!
For `a ≥ 2` the class of `a` modulo `a^n - 1` is a unit of order exactly `n`, and the order of a
unit divides `φ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_146572.main := by
  intro n a hn ha
  rcases Nat.lt_or_ge a 2 with h1 | h2
  · have : a = 1 := by omega
    subst this
    simp
  · have hpow : ∀ k : ℕ, 0 < k → 2 ≤ a ^ k := fun k hk => le_trans h2 (Nat.le_self_pow hk.ne' a)
    have hn2 := hpow n hn
    have han : ((a : ZMod (a ^ n - 1))) ^ n = 1 := by
      have h := (ZMod.natCast_eq_zero_iff (a ^ n - 1) (a ^ n - 1)).mpr dvd_rfl
      rw [Nat.cast_sub (by omega)] at h
      push_cast at h
      exact sub_eq_zero.mp h
    have hmul : (a : ZMod (a ^ n - 1)) * (a : ZMod (a ^ n - 1)) ^ (n - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
      exact han
    have hord : orderOf (Units.mkOfMulEqOne _ _ hmul) = n := by
      rw [orderOf_eq_iff hn]
      refine ⟨Units.ext (by simpa using han), fun k hkn hk hone => ?_⟩
      have h1 : ((a : ZMod (a ^ n - 1))) ^ k = 1 := by
        have := congrArg Units.val hone
        simpa using this
      have h2' : ((a ^ k : ℕ) : ZMod (a ^ n - 1)) = ((1 : ℕ) : ZMod (a ^ n - 1)) := by
        push_cast
        exact h1
      have h3 := (ZMod.natCast_eq_natCast_iff (a ^ k) 1 (a ^ n - 1)).mp h2'
      have hk2 := hpow k hk
      have h4 : a ^ n - 1 ∣ a ^ k - 1 := (Nat.modEq_iff_dvd' (by omega)).mp h3.symm
      have h5 := Nat.le_of_dvd (by omega) h4
      have h6 : a ^ k < a ^ n := Nat.pow_lt_pow_right (by omega) hkn
      omega
    have := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient (Units.mkOfMulEqOne _ _ hmul))
    rwa [hord] at this
