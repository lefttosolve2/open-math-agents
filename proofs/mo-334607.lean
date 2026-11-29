import OMAStatements.S_mo_334607
import Mathlib
open WithZero

theorem OMA.solution : type_of% @OMA.S_mo_334607.main := by
  intro F instFld instFin instDec K E Γ instGrp v hv Ω j c
  rintro ⟨D, hcont, hD⟩
  let p : ℕ := ringChar F
  have hp : 0 < p := (CharP.char_is_prime F p).pos
  have hpR : (p : RatFunc F) = 0 := CharP.cast_eq_zero (RatFunc F) p
  have hpΩ : (p : Ω) = 0 := by
    calc
      (p : Ω) = j (p : RatFunc F) := (map_natCast j p).symm
      _ = j 0 := congrArg j hpR
      _ = 0 := map_zero j
  have hzero : D (j (c Polynomial.X)) = 0 := by
    let a : E := (algebraMap K E) ((algebraMap (RatFunc F) K) (c Polynomial.X))
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq a hp
    have hT : j (c Polynomial.X) = ((algebraMap E Ω) w)^p := by
      change (algebraMap E Ω) a = ((algebraMap E Ω) w)^p
      rw [← hw, map_pow]
    rw [hT, D.leibniz_pow]
    simp [nsmul_eq_mul, hpΩ]
  have hone : D (j (c Polynomial.X)) = 1 := by
    have hx := hD Polynomial.X 1 (by simp)
    simpa using hx
  exact one_ne_zero (hone.symm.trans hzero)
