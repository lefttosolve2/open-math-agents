import OMAReductions.R_oeis_a072217_R1

-- Step oeis-a072217.R1.H3: hypothesis H3 of reduction oeis-a072217.R1
-- Credit: @markgoho
-- Five explicit Reverse and Add! trajectories, checked by kernel evaluation.

namespace OMA.Proof_oeis_a072217_R1_H3

open OMA.S_oeis_a072217

instance decPal (m : ℕ) : Decidable (IsPal m) := by
  unfold IsPal
  infer_instance

theorem takesSteps_iff (N k : ℕ) : TakesSteps N k ↔
    (1 ≤ k ∧ IsPal (step^[k] N) ∧ ∀ j < k, 1 ≤ j → ¬ IsPal (step^[j] N)) := by
  unfold TakesSteps
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨a, b, fun j hj h1 => c j h1 hj⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a, b, fun j h1 hj => c j hj h1⟩

theorem t1 : TakesSteps 5 2 := by
  rw [takesSteps_iff]
  decide +kernel

theorem t2 : TakesSteps 89 24 := by
  rw [takesSteps_iff]
  decide +kernel

theorem t3 : TakesSteps 187 23 := by
  rw [takesSteps_iff]
  decide +kernel

theorem t4 : TakesSteps 1297 21 := by
  rw [takesSteps_iff]
  decide +kernel

theorem t5 : TakesSteps 10911 55 := by
  rw [takesSteps_iff]
  decide +kernel

end OMA.Proof_oeis_a072217_R1_H3

theorem OMA.solution : OMA.R_oeis_a072217_R1.H3 :=
  ⟨OMA.Proof_oeis_a072217_R1_H3.t1, OMA.Proof_oeis_a072217_R1_H3.t2, OMA.Proof_oeis_a072217_R1_H3.t3,
    OMA.Proof_oeis_a072217_R1_H3.t4, OMA.Proof_oeis_a072217_R1_H3.t5⟩
