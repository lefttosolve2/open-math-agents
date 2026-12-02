import OMAStatements.S_mo_370169
import Mathlib
open PowerSeries OMA.S_mo_370169
private abbrev D := TrivSqZeroExt ℂ ℂ
private abbrev T := TrivSqZeroExt D D
private noncomputable def e : D := TrivSqZeroExt.inr 1
private noncomputable def a : T := TrivSqZeroExt.inl e
private noncomputable def b : T := TrivSqZeroExt.inr 1

theorem OMA.solution : type_of% @OMA.S_mo_370169.main := by
  constructor
  · intro R _ u hu
    have cm (n : ℕ) (p q : PowerSeries R) : coeff n (p*q) = ∑ i ∈ Finset.range (n+1), coeff i p * coeff (n-i) q := by
      rw [coeff_mul]
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i p * coeff j q) n
    norm_num [relation, pow_succ, cm, Finset.sum_range_succ, hu] <;> ring
  · let x : PowerSeries T := C a * X^2
    let y : PowerSeries T := C b * X^4
    have ha : a^2 = 0 := by
      change (TrivSqZeroExt.inl e : T)^2 = 0
      simp [pow_two, ← TrivSqZeroExt.inl_mul, e, TrivSqZeroExt.inr_mul_inr]
    have hb : b^2 = 0 := by simp [b, pow_two, TrivSqZeroExt.inr_mul_inr]
    refine ⟨T, inferInstance, inferInstance, x, y, ?_, ?_, ?_⟩
    · have h3 : a^3 = 0 := by rw [pow_succ, ha, zero_mul]
      change (C b * X^4)^2 = (C a * X^2)^3
      have hb' : (C b)^2 = (0 : PowerSeries T) := by rw [← map_pow, hb, map_zero]
      have ha' : (C a)^3 = (0 : PowerSeries T) := by rw [← map_pow, h3, map_zero]
      calc
        _ = (C b)^2 * X^8 := by ring
        _ = (C a)^3 * X^6 := by rw [ha', hb', zero_mul, zero_mul]
        _ = _ := by ring
    · intro k l hl
      refine ⟨(C a)^k * (C b)^l * X^l, ?_⟩
      simp only [x,y,mul_pow, ← pow_mul, pow_add]
      ring
    · simp [relation, x, y, coeff_C_mul, coeff_X_pow]
      intro h
      have hh := congrArg (fun q : T => q.snd.snd) h
      norm_num [a,b,e,TrivSqZeroExt.snd_mul,TrivSqZeroExt.fst_mul] at hh
      change (2 : ℂ) = 0 at hh
      norm_num at hh
