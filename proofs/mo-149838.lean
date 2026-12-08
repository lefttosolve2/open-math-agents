import OMAStatements.S_mo_149838
import Mathlib

-- Problem: mo-149838
-- Upstream: https://mathoverflow.net/questions/149838
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
-- The quintic sum x_i^5 + 5 prod x_i is smooth: at a singular point x_i^5 = -P for all i
-- (P = prod x_i), so P^5 = (-P)^5, hence P = 0 and x = 0.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149838.main) := by
  rintro ⟨x, hx0, -, h2⟩
  set P := ∏ i, x i with hP
  have h5 : ∀ i, x i ^ 5 = -P := by
    intro i
    have e := Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)
    have := congrArg (fun z => x i * z) (h2 i)
    simp only [mul_zero] at this
    linear_combination (1/5 : ℂ) * this - e + hP
  have hP5 : P ^ 5 = 0 := by
    have : P ^ 5 = ∏ i, x i ^ 5 := by rw [hP, Finset.prod_pow]
    rw [Finset.prod_congr rfl (fun i _ => h5 i), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at this
    linear_combination (1/2 : ℂ) * this
  have hP0 : P = 0 := pow_eq_zero_iff (by norm_num) |>.mp hP5
  apply hx0
  funext i
  have := h5 i
  rw [hP0, neg_zero] at this
  exact pow_eq_zero_iff (by norm_num) |>.mp this
