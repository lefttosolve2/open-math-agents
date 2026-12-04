import OMAStatements.S_mo_194392

namespace OMA.X_mo_194392
open OMA.S_mo_194392
lemma moment (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) (hab : a < b) :
    (∫ s in a..b, (f s - center f a b)^2) =
    (∫ s in a..b, (f s)^2) - (∫ s in a..b, f s)^2 / (b-a) := by
  let c := center f a b
  have fe : (fun s => (f s - center f a b)^2) =
      (fun s => (f s)^2 - (2*c)*f s + c^2) := by funext s; dsimp [c]; ring
  rw [fe, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  · dsimp [c,center]; field_simp [sub_ne_zero.mpr hab.ne']; ring
  all_goals apply Continuous.intervalIntegrable <;> fun_prop
lemma splitMoment (f : ℝ → ℝ) (hf : Continuous f) (L P : ℝ) (hp : 0 < P) (hpl : P < L) :
    (∫ s in (0:ℝ)..L, (f s-center f 0 L)^2) =
      (∫ s in (0:ℝ)..P, (f s-center f 0 P)^2) + (∫ s in P..L, (f s-center f P L)^2) +
      P*(L-P)/L * (center f 0 P - center f P L)^2 := by
  rw [moment f hf _ _ (hp.trans hpl), moment f hf _ _ hp, moment f hf _ _ hpl]
  simp only [center, sub_zero]
  have hsq : Continuous (fun x => f x ^ 2) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 P) (hf.intervalIntegrable P L),
      ← intervalIntegral.integral_add_adjacent_intervals (f := fun x => f x ^ 2) (hsq.intervalIntegrable 0 P) (hsq.intervalIntegrable P L)]
  field_simp [hp.ne', (hp.trans hpl).ne',sub_ne_zero.mpr hpl.ne']
  ring
end OMA.X_mo_194392

open OMA.S_mo_194392 OMA.X_mo_194392 in
theorem OMA.solution : type_of% @OMA.S_mo_194392.main := by
  intro X Y L P hX hY hp hpl
  have sep (a b : ℝ) : inertia X Y a b = (∫ s in a..b, (X s-center X a b)^2) +
      (∫ s in a..b, (Y s-center Y a b)^2) := by
    apply intervalIntegral.integral_add <;> apply Continuous.intervalIntegrable <;> fun_prop
  simp only [sep]
  linarith [splitMoment X hX L P hp hpl, splitMoment Y hY L P hp hpl]
