import OMAStatements.S_mo_425238

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_425238

theorem solution_proof :
    ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
      (Q : G → G → ℚ) (detQ : ℝ),
      (∀ x y z : G, Q (x + y) z = Q x z + Q y z) →
      (∀ x y z : G, Q x (y + z) = Q x y + Q x z) →
      (∀ x : G, x ≠ 0 → ∃ y : G, pairingExp Q x y ≠ 1) →
      |detQ| = (Fintype.card G : ℝ) →
      ∀ h h' : G,
        (Complex.ofReal (|detQ|))⁻¹ *
            ∑ h'' : G, pairingExp Q (h - h') h'' =
          if h = h' then 1 else 0 := by
  intro G _ _ _ Q detQ haddL haddR hnondeg hdet h h'
  have hQ0 : ∀ x : G, Q 0 x = 0 := by
    intro x
    have h0 := haddL 0 0 x
    simp at h0
    exact h0
  by_cases heq : h = h'
  · subst heq
    rw [if_pos rfl, sub_self]
    have hterm : ∀ x : G, pairingExp Q 0 x = 1 := by
      intro x
      simp [pairingExp, hQ0 x]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hdet]
    have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := by
      have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨h⟩
      exact_mod_cast hpos.ne'
    simpa using inv_mul_cancel₀ hcard_ne
  · rw [if_neg heq]
    have hsub_ne : h - h' ≠ 0 := sub_ne_zero.mpr heq
    obtain ⟨y, hy⟩ := hnondeg (h - h') hsub_ne
    set S : ℂ := ∑ h'' : G, pairingExp Q (h - h') h''
    have hshift : S = pairingExp Q (h - h') y * S := by
      rw [Finset.mul_sum]
      refine (Equiv.sum_comp (Equiv.addLeft y) (fun z => pairingExp Q (h - h') z)).symm.trans ?_
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Equiv.coe_addLeft, pairingExp, haddR, Rat.cast_add, mul_add, Complex.exp_add]
    have hS0 : S = 0 := by
      have hmul : (1 - pairingExp Q (h - h') y) * S = 0 := by
        calc
          (1 - pairingExp Q (h - h') y) * S = S - pairingExp Q (h - h') y * S := by ring
          _ = 0 := sub_eq_zero.mpr hshift
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact absurd (sub_eq_zero.mp h1).symm hy
      · exact h2
    simp [S, hS0]

end OMA.S_mo_425238

theorem OMA.solution : type_of% @OMA.S_mo_425238.main :=
  OMA.S_mo_425238.solution_proof
