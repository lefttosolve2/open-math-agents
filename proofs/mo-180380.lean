import OMAStatements.S_mo_180380
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_180380.main := by
  intro a T o
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε t
    have h1 : HasDerivAt (fun s : ℝ => s^2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun s : ℝ => s^3) (3 * t^2) t := by
      simpa using hasDerivAt_pow 3 t
    have h0 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
    have hin : HasDerivAt (fun s : ℝ => a*s + ε*(T*s^2/2 - s^3/3)) (a + ε*t*(T-t)) t := by
      have h3 : HasDerivAt (fun s : ℝ => a*s + ε*(T*s^2/2 - s^3/3))
          (a * 1 + ε * (T * (2 * t) / 2 - 3 * t^2 / 3)) t :=
        (h0.const_mul a).add ((((h1.const_mul T).div_const 2).sub (h2.div_const 3)).const_mul ε)
      refine h3.congr_deriv ?_
      ring
    have h4 := hin.exp
    refine h4.congr_deriv ?_
    ring
  · intro ε
    simp
  · constructor <;> ring
  · have hin : HasDerivAt (fun ε : ℝ => a*T + ε*(T*T^2/2 - T^3/3)) (T*T^2/2 - T^3/3) 0 := by
      have h5 : HasDerivAt (fun ε : ℝ => ε) 1 0 := hasDerivAt_id' 0
      have h6 : HasDerivAt (fun ε : ℝ => a*T + ε*(T*T^2/2 - T^3/3))
          (1 * (T*T^2/2 - T^3/3)) 0 :=
        (h5.mul_const (T*T^2/2 - T^3/3)).const_add (a*T)
      refine h6.congr_deriv ?_
      ring
    have h4 := (hin.exp).const_mul o
    refine h4.congr_deriv ?_
    simp only [zero_mul, add_zero]
    ring
