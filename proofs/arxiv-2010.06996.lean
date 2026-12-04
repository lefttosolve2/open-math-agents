import OMAStatements.S_arxiv_2010_06996

-- Problem: arxiv-2010.06996
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_06996.main := by
  intro n i C r q a hCi hr hC hr1 hq
  have hc2 : ∀ (r e : ℤ), OMA.S_arxiv_2010_06996.cartanDrinfeld q a r 2 e =
      OMA.S_arxiv_2010_06996.spectral q a (e - r) * OMA.S_arxiv_2010_06996.spectral q a (e + r) := by
    intro r e
    unfold OMA.S_arxiv_2010_06996.cartanDrinfeld
    exact if_pos rfl
  have hc0 : ∀ (r e : ℤ), OMA.S_arxiv_2010_06996.cartanDrinfeld q a r 0 e = 1 := by
    intro r e
    unfold OMA.S_arxiv_2010_06996.cartanDrinfeld
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have hcm1 : ∀ (r e : ℤ), OMA.S_arxiv_2010_06996.cartanDrinfeld q a r (-1) e = (OMA.S_arxiv_2010_06996.spectral q a e)⁻¹ := by
    intro r e
    unfold OMA.S_arxiv_2010_06996.cartanDrinfeld
    rw [if_neg (by decide), if_pos rfl]
  have hcm2 : ∀ (r e : ℤ), OMA.S_arxiv_2010_06996.cartanDrinfeld q a r (-2) e =
      (OMA.S_arxiv_2010_06996.spectral q a (e - 1) * OMA.S_arxiv_2010_06996.spectral q a (e + 1))⁻¹ := by
    intro r e
    unfold OMA.S_arxiv_2010_06996.cartanDrinfeld
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
  have hcm3 : ∀ (r e : ℤ), OMA.S_arxiv_2010_06996.cartanDrinfeld q a r (-3) e =
      (OMA.S_arxiv_2010_06996.spectral q a (e - 2) * OMA.S_arxiv_2010_06996.spectral q a e * OMA.S_arxiv_2010_06996.spectral q a (e + 2))⁻¹ := by
    intro r e
    unfold OMA.S_arxiv_2010_06996.cartanDrinfeld
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  have key : ∀ (r c : ℤ), (c = 2 ∨ c = 0 ∨ c = -1 ∨ ((c = -2 ∨ c = -3) ∧ r = 1)) →
      OMA.S_arxiv_2010_06996.spectral q a (-(r * c)) / OMA.S_arxiv_2010_06996.spectral q a (r * c) =
        OMA.S_arxiv_2010_06996.cartanDrinfeld q a r c (-r) / OMA.S_arxiv_2010_06996.cartanDrinfeld q a r c r := by
    rintro r c (rfl | rfl | rfl | ⟨rfl | rfl, rfl⟩)
    · rw [hc2, hc2, show (-r - r : ℤ) = -(r * 2) from by ring,
        show (-r + r : ℤ) = 0 from by ring, show (r - r : ℤ) = 0 from by ring,
        show (r + r : ℤ) = r * 2 from by ring, div_eq_div_iff_mul_eq_mul]
      ac_rfl
    · rw [hc0, hc0, show (-(r * 0) : ℤ) = 0 from by ring, show (r * 0 : ℤ) = 0 from by ring]
      simp
    · rw [hcm1, hcm1, inv_div_inv, show (-(r * -1) : ℤ) = r from by ring,
        show (r * -1 : ℤ) = -r from by ring]
    · rw [hcm2, hcm2, inv_div_inv]
      show OMA.S_arxiv_2010_06996.spectral q a 2 / OMA.S_arxiv_2010_06996.spectral q a (-2) =
        (OMA.S_arxiv_2010_06996.spectral q a 0 * OMA.S_arxiv_2010_06996.spectral q a 2) / (OMA.S_arxiv_2010_06996.spectral q a (-2) * OMA.S_arxiv_2010_06996.spectral q a 0)
      rw [div_eq_div_iff_mul_eq_mul]
      ac_rfl
    · rw [hcm3, hcm3, inv_div_inv]
      show OMA.S_arxiv_2010_06996.spectral q a 3 / OMA.S_arxiv_2010_06996.spectral q a (-3) =
        (OMA.S_arxiv_2010_06996.spectral q a (-1) * OMA.S_arxiv_2010_06996.spectral q a 1 * OMA.S_arxiv_2010_06996.spectral q a 3) /
          (OMA.S_arxiv_2010_06996.spectral q a (-3) * OMA.S_arxiv_2010_06996.spectral q a (-1) * OMA.S_arxiv_2010_06996.spectral q a 1)
      rw [div_eq_div_iff_mul_eq_mul]
      ac_rfl
  funext j
  unfold OMA.S_arxiv_2010_06996.rootMonomial
  congr 1
  apply key
  by_cases hj : j = i
  · left
    rw [hj, hCi]
  · rcases hC j hj with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨Or.inl h, hr1 j (Or.inl h)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Or.inr h, hr1 j (Or.inr h)⟩))
