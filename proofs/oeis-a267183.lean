import OMAStatements.S_oeis_a267183

-- s: a (n + 4) = a (n + 1) + 1 by one unfolding of T; both claims then split n into 0..4 and n + 5.
open OMA.S_oeis_a267183 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267183.main := by
  have s n : a (n + 4) = a (n + 1) + 1 := by rw [a, T]; rfl
  refine ⟨fun n h ↦ by obtain _|_|_|_|_|n := n <;> simp [s] at h ⊢; ring, ?_⟩
  ring_nf
  ext (_|_|_|_|_|n) <;> simp [coeff_mul_X_pow', coeff_X, s, ← map_ofNat C, -eq_intCast] <;> simp [a, T]
