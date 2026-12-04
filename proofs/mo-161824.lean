import OMAStatements.S_mo_161824

/-!
# Proof of MathOverflow 161824

Any integer Hadamard matrix of order `n > 2` satisfies `4 ∣ n`, directly from
`Matrix.IsHadamard.four_dvd_card`.
-/

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_161824.main := by
  intro n A hA hn
  simpa [Fintype.card_fin] using hA.four_dvd_card (by simpa [Fintype.card_fin] using hn)
