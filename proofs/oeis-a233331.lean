import OMAStatements.S_oeis_a233331

-- Problem: OEIS A233331 column, listed terms
-- Upstream: statements/oeis-a233331.lean (declaration OMA.S_oeis_a233331.main)
-- Proof: coefficients of PowerSeries.mk and nonnegativity of natural casts.

theorem OMA.solution : type_of% @OMA.S_oeis_a233331.main :=
  ⟨fun _ => PowerSeries.coeff_mk _ _, fun _ => Nat.cast_nonneg _⟩
