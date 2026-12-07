import OMAStatements.S_oeis_a267885

/-!
# A267885: the rows of Rule 235, read in base 10

From row 3 on, every cell is ON (and every cell outside the row is ON). Row `n + 1` is
therefore row `n` followed by two ON cells, so `a (n + 4) = 100 * a (n + 3) + 11`.
-/

namespace OMA.S_oeis_a267885

open PowerSeries

private theorem eca_iff : ∀ l c r : Bool, eca 235 l c r = true ↔
    ¬((¬l = true ∧ c = true ∧ ¬r = true) ∨ (l = true ∧ ¬c = true ∧ ¬r = true)) := by decide

private theorem state_on (t : ℕ) (i : ℤ) : state (t + 3) i = true := by
  induction t generalizing i with
  | zero => simp only [state, eca_iff, decide_eq_true_eq]; omega
  | succ t ih => rw [state, ih, ih, ih]; rfl

private theorem row_value (n : ℕ) : a (n + 3) * 9 + 1 =
    10 ^ (2 * (n + 3) + 1) := by
  simp only [a, state_on, ↓reduceIte]
  have reflected := Finset.sum_range_reflect (fun k : ℕ ↦ (10 : ℕ) ^ k) (2 * (n + 3) + 1)
  simp only [Nat.add_sub_cancel] at reflected
  rw [reflected]
  simpa using geom_sum_mul_add (9 : ℕ) (2 * (n + 3) + 1)

private theorem a_step (n : ℕ) : a (n + 4) = 100 * a (n + 3) + 11 := by
  have lower := row_value n
  have upper := row_value (n + 1)
  rw [show 2 * (n + 1 + 3) + 1 = (2 * (n + 3) + 1) + 2 by omega, pow_add] at upper
  norm_num at upper
  change a (n + 4) * 9 + 1 = _ at upper
  omega

end OMA.S_oeis_a267885

open OMA.S_oeis_a267885 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267885.main := by
  have R (n : ℕ) : (a (n + 5) : ℤ) = 101 * a (n + 4) - 100 * a (n + 3) := by
    have prev := a_step n
    have next : a (n + 5) = 100 * a (n + 4) + 11 := a_step (n + 1)
    omega
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    exact R m
  · have e : ∀ B : ℤ⟦X⟧, B * ((1 - X) * (1 - 100 * X)) =
        B - C 101 * (B * X ^ 1) + C 100 * (B * X ^ 2) := fun B => by simp only [map_ofNat]; ring
    rw [e]
    ext n
    simp only [map_add, map_sub, ← map_ofNat (C : ℤ →+* ℤ⟦X⟧), coeff_C_mul,
      coeff_mul_X_pow', coeff_C, coeff_one, coeff_X, coeff_mk]
    rcases n with _ | _ | _ | _ | _ | n <;> try decide +kernel
    simp [Nat.add_assoc, R n]
