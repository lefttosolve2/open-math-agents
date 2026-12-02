import OMAStatements.S_mo_319686

/-!
The registered target is Euclid's elementary finite-product observation, not
an answer about reverse mathematics. Statement credit: @yhay81, PR #126639.
Source: https://mathoverflow.net/questions/319686.
-/

theorem OMA.solution : type_of% @OMA.S_mo_319686.main := by
  intro S _ q hq hdiv hmem
  have hp : q ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem _ hmem
  have hsum : q ∣ (∏ p ∈ S, p) + 1 := by simpa [add_comm] using hdiv
  exact hq.not_dvd_one ((Nat.dvd_add_iff_right hp).mpr hsum)
