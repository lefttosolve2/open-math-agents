import OMAStatements.S_mo_482706
import Mathlib

open OMA.S_mo_482706

theorem OMA.solution : type_of% @OMA.S_mo_482706.main := by
  intro n j
  rintro ⟨o, i⟩
  let f : ℕ → ℂ := fun k => ((k : ℂ) + 1) * (n : ℂ)
  have a : (n : ℂ) ≠ 0 := by exact_mod_cast j.ne'
  have b : Function.Injective f := fun k l h => by
    have t := mul_right_cancel₀ a h
    exact_mod_cast add_right_cancel t
  have c : Set.range f ⊆ Set.range (fun r => (o r).trace) := by
    rintro _ ⟨k, rfl⟩
    let c : ℂ := (k : ℂ) + 1
    have u : c ≠ 0 := by
      dsimp [c]
      exact_mod_cast (Nat.succ_ne_zero k)
    have d : IsUnit (c • (1 : Mat n)) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ u
    obtain ⟨r, b, h, _, g⟩ := i _ d
    refine ⟨r, ?_⟩
    have e := congrArg Matrix.trace g
    rw [Matrix.trace_conj h, Matrix.trace_smul, Matrix.trace_one] at e
    simpa [f, c, smul_eq_mul] using e
  exact (Set.finite_range _).not_infinite ((Set.infinite_range_of_injective b).mono c)
