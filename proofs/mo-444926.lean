import OMAStatements.S_mo_444926
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_444926.main := by
  intro alpha ha m n p q h
  have hnq : n = q := by
    by_contra hne
    have hne' : ((n : ℝ)^2 - (q : ℝ)^2) ≠ 0 := by
      intro h0
      apply hne
      have h1 : (n : ℝ)^2 = (q : ℝ)^2 := by linarith
      have h2 : n^2 = q^2 := by exact_mod_cast h1
      exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) h2
    apply ha.ne_rat (((p : ℚ)^2 - (m : ℚ)^2) / ((n : ℚ)^2 - (q : ℚ)^2))
    push_cast
    rw [eq_div_iff hne']
    linarith
  subst hnq
  refine ⟨?_, rfl⟩
  have h1 : (m : ℝ)^2 = (p : ℝ)^2 := by linarith
  have h2 : m^2 = p^2 := by exact_mod_cast h1
  exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) h2
