import OMAReductions.R_mo_481127_R1

/-!
On the three allowed integers the fifth power is the identity. The
resulting weighted average can be a nonzero endpoint only if both
inputs equal that endpoint.
-/
-- Credit: @manolosake

private lemma fifth_on_unit (x : ℤ) (hx : |x| ≤ 1) : x ^ 5 = x := by
  obtain ⟨lo, hi⟩ := abs_le.mp hx
  interval_cases x <;> norm_num

theorem OMA.solution : OMA.R_mo_481127_R1.H2 := by
  intro x y z hx hy hz hn he
  rw [fifth_on_unit x hx, fifth_on_unit y hy, fifth_on_unit z hz] at he
  have hnz : z ≠ 0 := right_ne_zero_of_mul hn
  have := abs_le.mp hx
  have := abs_le.mp hy
  have := abs_le.mp hz
  omega
