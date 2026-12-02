import OMAStatements.S_mo_319686

-- Problem: Euclid's lemma on 1 + ∏ S (MathOverflow 319686)
-- Upstream: formal-conjectures statements/mo-319686.lean (declaration OMA.S_mo_319686.main)
-- Credit: @yhay81
-- If q ∈ S then q divides ∏ S, hence q divides 1, which no prime does.

theorem OMA.solution : type_of% @OMA.S_mo_319686.main := by
  intro S _ q hq hdvd hqS
  have h1 : q ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem _ hqS
  have : q ∣ 1 := (Nat.dvd_add_right h1).1 (by rwa [add_comm] at hdvd)
  exact hq.one_lt.ne' (Nat.dvd_one.1 this)
