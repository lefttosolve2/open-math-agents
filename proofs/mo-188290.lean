import OMAStatements.S_mo_188290
import Mathlib

open OMA.S_mo_188290

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188290.main) := by
  intro h
  obtain ⟨solve, _, hs⟩ := h
  have hI : IsIntegral ℚ Complex.I := by
    apply IsIntegral.of_pow (n := 2) (by norm_num)
    simpa only [Complex.I_sq] using (isIntegral_one (R := ℚ) (B := ℂ)).neg
  have heq : minpoly ℚ (1 - Complex.I) = minpoly ℚ (1 + Complex.I) := by
    have hh := minpoly.algEquiv_eq (Complex.conjAe.restrictScalars ℚ) (1 + Complex.I)
    simpa [sub_eq_add_neg] using hh
  let m := (minpoly ℚ (1 + Complex.I)).natDegree + (minpoly ℚ (0 : ℂ)).natDegree + 1
  have ha : HasDegreeBound m (1 + Complex.I) := by
    constructor
    · exact isIntegral_one.add hI
    · dsimp [m]; omega
  have hb : HasDegreeBound m (1 - Complex.I) := by
    constructor
    · exact isIntegral_one.sub hI
    · rw [heq]; dsimp [m]; omega
  have hz : HasDegreeBound m (0 : ℂ) := by
    constructor
    · exact isIntegral_zero
    · dsimp [m]; omega
  have hin : inputOf m ha ha hz = inputOf m hb ha hz := by
    apply Subtype.ext
    simp only [inputOf, heq]
  have hy : (solve (inputOf m ha ha hz)).Contains 1 := by
    apply (hs m (1 + Complex.I) (1 + Complex.I) 0 ha ha hz 1).mpr
    refine ⟨by norm_num, 1, 0, ?_⟩
    simp
  rw [hin] at hy
  obtain ⟨_, r, s, hrs⟩ := (hs m (1 - Complex.I) (1 + Complex.I) 0 hb ha hz 1).mp hy
  have hr := congrArg Complex.re hrs
  have hi := congrArg Complex.im hrs
  simp at hr hi
  linarith
