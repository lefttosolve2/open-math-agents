import FormalConjectures.ErdosProblems.«422»

/-! The recurrence's positivity bound at n + 1 supplies the eventual linear bound. -/

open Filter

noncomputable def OMA.answer : ℕ+ → ℝ := fun n => n

theorem OMA.solution : Erdos422.erdos_422.variants.growth_rate.answer = OMA.answer →
    type_of% @Erdos422.erdos_422.variants.growth_rate := by
  intro h f hf
  rw [h]
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (2 : ℕ+)] with n hn
  have hlt := (hf.2.2 (n + 1) (Nat.lt_succ_of_le hn)).1
  rw [PNat.add_sub] at hlt
  simpa [OMA.answer] using (show (f n : ℝ) ≤ n by exact_mod_cast Nat.le_of_lt_succ hlt)

