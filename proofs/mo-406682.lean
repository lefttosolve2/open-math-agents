import OMAStatements.S_mo_406682
import Mathlib

-- Problem mo-406682: the claim fails for n = 3. The midpoints (1, 0), (0, 1), (1, 1) of the
-- triangle (0, 0), (2, 0), (0, 2) lie on no line: a + b x + c y vanishing at the three points
-- forces a = b = c = 0.
-- Upstream: statements/mo-406682.lean (declaration OMA.S_mo_406682.main)

namespace OMA.P_mo_406682

open OMA.S_mo_406682

/-- The triangle `(0, 0), (2, 0), (0, 2)`. -/
def T : Fin 3 → ℝ × ℝ := ![(0, 0), (2, 0), (0, 2)]

theorem T_inj : Function.Injective T := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [T, Prod.ext_iff]

theorem polyEval_one (a : ℕ → ℕ → ℝ) (p : ℝ × ℝ) :
    polyEval 1 a p = a 0 0 + a 0 1 * p.2 + a 1 0 * p.1 := by
  simp [polyEval, Finset.sum_range_succ]

end OMA.P_mo_406682

open OMA.S_mo_406682 OMA.P_mo_406682 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406682.main) := by
  intro h
  obtain ⟨a, ⟨i, j, hij, hne⟩, hmid⟩ := h 3 le_rfl T T_inj
  have h01 := hmid 0 1 (by decide)
  have h02 := hmid 0 2 (by decide)
  have h12 := hmid 1 2 (by decide)
  have t0 : T 0 = (0, 0) := rfl
  have t1 : T 1 = (2, 0) := rfl
  have t2 : T 2 = (0, 2) := rfl
  simp only [show (3 : ℕ) - 2 = 1 from rfl, polyEval_one, mid, t0, t1, t2] at h01 h02 h12 hij
  norm_num at h01 h02 h12
  have e00 : a 0 0 = 0 := by linarith
  have e01 : a 0 1 = 0 := by linarith
  have e10 : a 1 0 = 0 := by linarith
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all <;> omega
