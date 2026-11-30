import OMAStatements.S_mo_109968
import Mathlib

open OMA.S_mo_109968 Polynomial
open scoped nonZeroDivisors

namespace OMA

private theorem candidate_of_root {p : ℚ[X]} {r : ℚ} (hc : p.coeff 0 ≠ 0) (hr : p.eval r = 0) :
    candidate p r := by
  rw [candidate, if_neg hc]
  dsimp only
  let q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) p
  have hq : aeval r q = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ p (by simpa using hr)
  refine ⟨IsFractionRing.num ℤ r, IsFractionRing.den ℤ r,
    num_dvd_of_is_root hq, den_dvd_of_is_root hq, ?_, ?_⟩
  · exact nonZeroDivisors.ne_zero (IsFractionRing.den ℤ r).property
  · exact (IsFractionRing.mk'_num_den' ℤ r).symm

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_109968.main := by
  have aux (n : ℕ) (p : ℚ[X]) (hn : p.natDegree = n) :
      p.Splits ↔ coefficientTest n p := by
    induction n generalizing p with
    | zero => exact ⟨fun _ => hn, Splits.of_natDegree_eq_zero⟩
    | succ n ih =>
      have hp : p ≠ 0 := fun h => by simp [h] at hn
      have hquot (r : ℚ) : (p /ₘ (X - C r)).natDegree = n := by
        rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C, hn]
        omega
      have hfact (r : ℚ) (hr : p.eval r = 0) : (p /ₘ (X - C r)) * (X - C r) = p := by
        have h := modByMonic_add_div p (X - C r)
        rw [modByMonic_X_sub_C_eq_C_eval, hr, C_0, zero_add, mul_comm] at h
        exact h
      constructor
      · intro hs
        have hroot : ∃ r, candidate p r ∧ p.eval r = 0 := by
          by_cases hc : p.coeff 0 = 0
          · exact ⟨0, by simp [candidate, hc], by rwa [← coeff_zero_eq_eval_zero]⟩
          · have hdeg : p.natDegree ≠ 0 := by rw [hn]; exact Nat.succ_ne_zero _
            obtain ⟨r, hr⟩ := hs.exists_eval_eq_zero
              (by simpa using degree_ne_of_natDegree_ne hdeg)
            exact ⟨r, OMA.candidate_of_root hc hr, hr⟩
        obtain ⟨r, hc, hr⟩ := hroot
        have hd : p /ₘ (X - C r) ∣ p := ⟨X - C r, (hfact r hr).symm⟩
        exact ⟨r, hc, hr, (ih _ (hquot r)).1 (hs.of_dvd hp hd)⟩
      · rintro ⟨r, _, hr, ht⟩
        rw [← hfact r hr]
        exact ((ih _ (hquot r)).2 ht).mul (Splits.X_sub_C r)
  exact fun p => aux _ p rfl
