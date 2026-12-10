import OMAStatements.S_oeis_a397588
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPowerSeries.Expand

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a397588.main := fun A _ hA n hn => by
  have sq_exp (B : PowerSeries (ZMod 2)) : B ^ 2 = MvPowerSeries.expand 2 (by decide) B := by
    rw [← MvPowerSeries.map_frobenius_expand 2 (by decide)]
    exact MvPowerSeries.ext fun m => by rw [MvPowerSeries.coeff_map]; exact ZMod.pow_card _
  have sq_even (B : PowerSeries (ZMod 2)) (m : ℕ) : coeff (2 * m) (B ^ 2) = coeff m B := by
    rw [sq_exp]
    change (MvPowerSeries.expand 2 (by decide) B).coeff (Finsupp.single () (2 * m)) = B.coeff m
    rw [show Finsupp.single () (2 * m) = 2 • Finsupp.single () m from Finsupp.ext fun () => by simp [two_mul],
      MvPowerSeries.coeff_expand_smul]
    exact coeff_coeToMvPowerSeries m
  have sq_odd (B : PowerSeries (ZMod 2)) {k : ℕ} (hk : ¬ 2 ∣ k) : coeff k (B ^ 2) = 0 := by
    rw [sq_exp]; exact MvPowerSeries.coeff_expand_of_not_dvd 2 (by decide) B (i := ()) (by simpa using hk)
  let red := Int.castRingHom (ZMod 2)
  let B := map red A
  have hB : B = X + B ^ 2 := by
    have hDeriv (f : PowerSeries ℤ) : map red (derivative ℤ f) = derivative (ZMod 2) (map red f) :=
      PowerSeries.ext fun k => by simp only [coeff_map, coeff_derivative, map_mul, map_add, map_natCast, map_one]
    have htwo : (↑(2 : ℕ) : PowerSeries (ZMod 2)) = 0 := by
      rw [← map_natCast (C (R := ZMod 2)) 2, show (↑(2 : ℕ) : ZMod 2) = 0 by decide, map_zero]
    have h := congrArg (map red) hA
    simp only [map_add, map_X, hDeriv, map_mul, map_pow] at h
    change B = X + derivative (ZMod 2) (X * B ^ 2) at h
    rwa [Derivation.leibniz, derivative_X, show derivative (ZMod 2) (B ^ 2) = 0 by simp only [derivative_pow, htwo, zero_mul],
      smul_zero, zero_add, smul_eq_mul, mul_one] at h
  have hiff : ∀ m : ℕ, 1 ≤ m → (coeff m B = 1 ↔ ∃ k : ℕ, m = 2 ^ k) := fun m hm => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have hc := congrArg (coeff m) hB
      simp only [map_add, coeff_X] at hc
      by_cases h1 : m = 1
      · subst m
        have hb : coeff 1 B = 1 := by simpa [sq_odd B (by decide : ¬ 2 ∣ (1 : ℕ))] using hc
        exact ⟨fun _ => ⟨0, by norm_num⟩, fun _ => hb⟩
      · rw [if_neg h1, zero_add] at hc
        by_cases h2 : 2 ∣ m
        · obtain ⟨q, rfl⟩ := h2
          rw [sq_even] at hc
          rw [hc, ih q (by omega) (by omega)]
          exact ⟨fun ⟨k, hk⟩ => ⟨k + 1, by rw [hk, pow_succ']⟩, fun ⟨k, hk⟩ => match k with
            | 0 => by simp at hk
            | k + 1 => ⟨k, by rw [pow_succ'] at hk; omega⟩⟩
        · rw [sq_odd B h2] at hc
          exact ⟨fun h => (zero_ne_one (hc.symm.trans h)).elim, fun ⟨k, hk⟩ => match k with
            | 0 => (h1 (by simpa using hk)).elim
            | k + 1 => (h2 ⟨2 ^ k, by simpa [pow_succ'] using hk⟩).elim⟩
  simpa only [B, red, coeff_map, Int.coe_castRingHom] using hiff n hn
