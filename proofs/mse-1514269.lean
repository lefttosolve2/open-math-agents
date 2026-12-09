import OMAStatements.S_mse_1514269
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1514269.main := by
  rintro ⟨e⟩
  obtain ⟨q, hq⟩ : ∃ q : ℚ, Multiplicative.ofAdd q = e.symm (Units.mk0 (2 : ℚ) two_ne_zero) :=
    ⟨_, ofAdd_toAdd _⟩
  have hx : (Multiplicative.ofAdd (q / 2)) ^ 2 = Multiplicative.ofAdd q := by
    rw [← ofAdd_nsmul, two_nsmul, add_halves]
  have hv : (e (Multiplicative.ofAdd (q / 2))) ^ 2 = Units.mk0 (2 : ℚ) two_ne_zero := by
    rw [← map_pow, hx, hq, MulEquiv.apply_symm_apply]
  have h2 : ((e (Multiplicative.ofAdd (q / 2)) : ℚ)) ^ 2 = 2 := by
    have := congrArg (fun w : ℚˣ => (w : ℚ)) hv
    simpa using this
  apply irrational_sqrt_two
  refine Set.mem_range.mpr ⟨|((e (Multiplicative.ofAdd (q / 2)) : ℚ))|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  exact_mod_cast h2
