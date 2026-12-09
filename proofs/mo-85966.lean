import OMAStatements.S_mo_85966

open OMA.S_mo_85966

theorem OMA.solution : type_of% @OMA.S_mo_85966.main := by
  intro p hp f x n hu hd
  let v : PadicInt p := ↑(hu.unit⁻¹)
  have hv : f.derivative.eval x * v = 1 := by
    calc
      f.derivative.eval x * v = (↑hu.unit : PadicInt p) * v :=
        congrArg (fun a : PadicInt p => a * v) hu.unit_spec.symm
      _ = 1 := by simp [v]
  have hc : f.derivative.eval x * -(f.eval x * v) = -(f.eval x) := by
    calc
      _ = -(f.eval x * (f.derivative.eval x * v)) := by ring
      _ = _ := by rw [hv, mul_one]
  obtain ⟨c, h⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add f x
    (-(f.eval x * v))
  change (p : PadicInt p) ^ (2 * n) ∣ f.eval (x - f.eval x * v)
  rw [sub_eq_add_neg, ← h, hc, add_assoc, neg_add_cancel, add_zero]
  obtain ⟨a, ha⟩ := hd
  use c * (a * v) ^ 2
  rw [ha, pow_mul, mul_pow]
  ring
