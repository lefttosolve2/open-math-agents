import OMAStatements.S_mse_1902849
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1902849.main := by
  intro a h0 h1
  have hanti : Antitone (fun n : ℕ => a ^ n) := fun m n hmn => pow_le_pow_of_le_one h0.le h1.le hmn
  have hb : BddBelow (Set.range fun n : ℕ => a ^ n) := ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have h := tendsto_atTop_ciInf hanti hb
  exact tendsto_nhds_unique h (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1)
