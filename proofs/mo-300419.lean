import OMAStatements.S_mo_300419
import Mathlib

-- Problem: mo-300419
-- Upstream: https://mathoverflow.net/questions/300419
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_300419

open OMA.S_mo_300419 Polynomial

theorem cotangent {K V_W V_Z : Type*} [Field K] [AddCommGroup V_W] [AddCommGroup V_Z]
    (gStar : V_W →+ V_Z) (c : K) :
    (∀ x, cotangentBeta K gStar (cotangentAlpha gStar c x) = 0) ∧
    Function.Surjective (cotangentBeta K gStar) ∧
    (IsShortExactCotangent gStar c ↔ c ≠ 0) := by
  have hComplex : ∀ x, cotangentBeta K gStar (cotangentAlpha gStar c x) = 0 := by
    intro x
    simp [cotangentAlpha, cotangentBeta]
  have hSurj : Function.Surjective (cotangentBeta K gStar) := by
    intro z
    exact ⟨((0, z), 0), by simp [cotangentBeta]⟩
  refine ⟨hComplex, hSurj, ⟨?_, ?_⟩⟩
  · intro h hc
    have hEqual : cotangentAlpha gStar c (1, 0) = cotangentAlpha gStar c (0, 0) := by
      simp [hc, cotangentAlpha]
    exact one_ne_zero (congrArg Prod.fst (h.1 hEqual))
  · intro hc
    refine ⟨?_, hSurj, ?_⟩
    · intro a b h
      apply Prod.ext
      · have hFirst : c * a.1 = c * b.1 := congrArg (fun y => y.1.1) h
        exact mul_left_cancel₀ hc hFirst
      · have hSecond : -a.2 = -b.2 := congrArg Prod.snd h
        exact neg_injective hSecond
    · rintro ⟨⟨a, z⟩, w⟩
      constructor
      · intro h
        change z + gStar w = 0 at h
        have hz : z = -gStar w := eq_neg_of_add_eq_zero_left h
        have ha : c * (a / c) = a := by
          field_simp
        exact ⟨(a / c, -w), by simp [cotangentAlpha, ha, hz]⟩
      · rintro ⟨x, hx⟩
        simpa only [hx] using hComplex x

theorem conormal {K : Type*} [Field K] (u : Polynomial K) (hu : u.eval 0 ≠ 0) :
    conormalDerivCoeff u 1 = u.eval 0 ∧
    (∀ e : ℕ, 2 ≤ e → conormalDerivCoeff u e = 0) ∧
    (∀ e : ℕ, 1 ≤ e → (conormalDerivCoeff u e ≠ 0 ↔ e = 1)) := by
  have hOne : conormalDerivCoeff u 1 = u.eval 0 := by
    simp [conormalDerivCoeff, derivative_mul]
  have hHigher : ∀ e : ℕ, 2 ≤ e → conormalDerivCoeff u e = 0 := by
    intro e he
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = k + 2 := ⟨e - 2, by omega⟩
    simp [conormalDerivCoeff, derivative_mul, derivative_X_pow, pow_succ]
  refine ⟨hOne, hHigher, ?_⟩
  intro e he
  constructor
  · intro h
    by_contra hne
    exact h (hHigher e (by omega))
  · rintro rfl
    rwa [hOne]

theorem logarithmic {K : Type*} [Field K] (u : Polynomial K) (e : ℕ) (he : 1 ≤ e) :
    X * derivative (u * X ^ e) = logDerivNumer u e * X ^ e ∧
    (u.eval 0 ≠ 0 → logResidueAtZero u e = (e : K)) := by
  constructor
  · have hPow : (X : Polynomial K) * X ^ (e - 1) = X ^ e := by
      rw [← pow_succ', Nat.sub_add_cancel he]
    rw [derivative_mul, derivative_X_pow, logDerivNumer, mul_add, add_mul, add_comm]
    rw [← mul_assoc X (derivative u) (X ^ e)]
    congr 1
    calc
      X * (u * (C (e : K) * X ^ (e - 1))) =
          (C (e : K) * u) * (X * X ^ (e - 1)) := by ac_rfl
      _ = _ := by rw [hPow]
  · intro hu
    simp [logResidueAtZero, logDerivNumer, hu]

theorem tame_eq (n : ℕ) (a b : ℤ) :
    tameResidueMod n a = tameResidueMod n b ↔ (n : ℤ) ∣ a - b := by
  change (a : ZMod n) = (b : ZMod n) ↔ _
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

end OMA.Aux_mo_300419

theorem OMA.solution : type_of% @OMA.S_mo_300419.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K V_W V_Z _ _ _ gStar c
    exact OMA.Aux_mo_300419.cotangent gStar c
  · intro K _ u hu
    exact OMA.Aux_mo_300419.conormal u hu
  · intro K _ u e he
    exact OMA.Aux_mo_300419.logarithmic u e he
  · intro n e m
    simp [OMA.S_mo_300419.tameResidueMod]
  · intro n m
    rw [one_mul]
  · intro n e _
    exact OMA.Aux_mo_300419.tame_eq n (e : ℤ) 1
  · intro n hn h
    have hd := (OMA.Aux_mo_300419.tame_eq n 2 1).mp h
    norm_num at hd
    have hdNat : n ∣ 1 := by exact_mod_cast hd
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hdNat
    omega
