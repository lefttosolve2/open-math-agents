import OMAStatements.S_oeis_a363308
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open PowerSeries OMA.S_oeis_a363308

private lemma csq (f : PowerSeries (ZMod 2)) (n : ℕ) : coeff n (f ^ 2) = if Even n then coeff (n / 2) f else 0 := by
  have hsq : ∀ x : ZMod 2, x ^ 2 = x := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf : frobenius (ZMod 2) 2 = RingHom.id _ := RingHom.ext hsq
  have hs : f ^ 2 = f.expand 2 (by decide) := by
    simpa only [hf, MvPowerSeries.map_id, RingHom.id_apply, expand] using (MvPowerSeries.map_frobenius_expand 2 (by decide) (f := f)).symm
  simp only [hs, coeff_expand, even_iff_two_dvd]

private lemma cfq (v : PowerSeries (ZMod 2)) (hv : v + v ^ 2 = X) (h0 : v.constantCoeff = 0) (n : ℕ) :
    v.coeff n = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n; rw [coeff_zero_eq_constantCoeff_apply, h0]
      refine ⟨fun h => ((by decide : (0 : ZMod 2) ≠ 1) h).elim, fun ⟨k, hk⟩ => ?_⟩
      have : 0 < 2 ^ k := by positivity
      omega
    have hc := congrArg (coeff n) hv; rw [map_add, csq, coeff_X] at hc
    by_cases he : n = 1
    · subst n; simp [show ¬Even (1 : ℕ) by decide] at hc; exact iff_of_true hc ⟨0, rfl⟩
    rw [if_neg he] at hc
    have pt : (∃ k : ℕ, n = 2 ^ k) ↔ Even n ∧ ∃ k : ℕ, n / 2 = 2 ^ k := by
      constructor
      · rintro ⟨_ | k, rfl⟩
        · exact (he rfl).elim
        · rw [pow_succ']; exact ⟨⟨2 ^ k, by omega⟩, k, by omega⟩
      · rintro ⟨⟨m, rfl⟩, k, hk⟩; exact ⟨k + 1, by rw [pow_succ']; omega⟩
    rw [pt]; by_cases hn : Even n
    · rw [if_pos hn] at hc; rw [(by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) _ _ hc, ih _ (by omega)]; simp [hn]
    · rw [if_neg hn, add_zero] at hc; simp [hc, hn]

theorem OMA.solution : type_of% @OMA.S_oeis_a363308.main := fun C hC n => by
  classical
  let φ := map (Int.castRingHom (ZMod 2))
  have hys : HasSubst (X * C ^ 3) := HasSubst.of_constantCoeff_zero' (by simp)
  have hFeq : subst (X * C ^ 3) C = 1 + X * C ^ 3 * (subst (X * C ^ 3) C) ^ 2 := by
    have h := congrArg (substAlgHom (R := ℤ) hys) hC
    rwa [map_add, map_one, map_mul, map_pow, substAlgHom_X, coe_substAlgHom] at h
  set F := subst (X * C ^ 3) C; set c := φ C; set F2 := φ F
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by rw [← map_ofNat (PowerSeries.C (R := ZMod 2)), show (2 : ZMod 2) = 0 by decide, map_zero]
  have hX : φ X = X := map_X _
  have hc : c = 1 + X * c ^ 2 := by have h := congrArg φ hC; rwa [map_add, map_one, map_mul, map_pow, hX] at h
  have hF2 : F2 = 1 + X * c ^ 3 * F2 ^ 2 := by have h := congrArg φ hFeq; rwa [map_add, map_one, map_mul, map_mul, map_pow, map_pow, hX] at h
  have hc1 : c + X * c ^ 2 = 1 := by linear_combination hc + X * c ^ 2 * h2
  have hu : X * c + (X * c) ^ 2 = X := by linear_combination X * hc1
  have hG : 1 + X * c = 1 + X * c ^ 3 * (1 + X * c) ^ 2 := by linear_combination -(X * c * (1 + c + X * c ^ 2)) * hc1
  have hF2G : F2 = 1 + X * c := sub_eq_zero.mp ((IsUnit.mul_right_eq_zero (isUnit_iff_constantCoeff.mpr (by simp) :
    IsUnit (1 - X * c ^ 3 * (F2 + (1 + X * c))))).mp (by linear_combination hF2 - hG))
  have od : Odd (coeff n F) ↔ ((coeff n F : ℤ) : ZMod 2) = 1 :=
    ⟨fun ⟨k, hk⟩ => by rw [hk]; push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add],
     fun h => by
       rcases Int.even_or_odd (coeff n F) with ⟨k, hk⟩ | ho
       · rw [← two_mul] at hk; rw [hk] at h
         simp [show (2 : ZMod 2) = 0 by decide] at h
       · exact ho⟩
  rw [od, show ((coeff n F : ℤ) : ZMod 2) = coeff n (1 + X * c) by rw [← hF2G, coeff_map]; rfl, map_add, coeff_one]
  by_cases hn : n = 0
  · subst n; simp [coeff_zero_eq_constantCoeff_apply]
  · simpa [hn] using cfq (X * c) hu (by simp) n
