import OMAStatements.S_mo_218070

open OMA.S_mo_218070
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_218070.main := by
  intro s k m ell hell _ p hd hb hi
  classical
  constructor
  · have hp : Function.Injective p := by
      intro i j hp
      by_contra h
      exact hd i j h (by rw [hp])
    simpa using Fintype.card_le_of_injective p hp
  · let block (u : Fin m × Fin k) := (Finset.univ : Finset (Fin (s * k))).filter
      fun x => p u.1 x = u.2
    let choices (u : Fin m × Fin k) := (block u).powersetCard (ell + 1)
    let all := (Finset.univ : Finset (Fin (s * k))).powersetCard (ell + 1)
    have hc (u : Fin m × Fin k) : (choices u).card = s.choose (ell + 1) := by
      rw [Finset.card_powersetCard, hb]
    have hcard : (Finset.univ.sigma choices).card ≤ all.card := by
      let forget (u : Sigma fun _ : Fin m × Fin k => Finset (Fin (s*k))) := u.2
      apply Finset.card_le_card_of_injOn forget
      · intro u hu
        have h := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hu).2
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h.2⟩
      · rintro ⟨⟨i, a⟩, u⟩ h1 ⟨⟨j, b⟩, v⟩ h2 huv
        change u = v at huv
        subst v
        have hu := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h1).2
        have hv := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h2).2
        have husize : u.card = ell + 1 := hu.2
        have hij : i = j := by
          by_contra h
          have hsub : u ⊆ ((Finset.univ : Finset (Fin (s * k))).filter
              fun x => p i x = a ∧ p j x = b) := by
            intro x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp
              (hu.1 hx)).2, (Finset.mem_filter.mp (hv.1 hx)).2⟩
          have hc' := (Finset.card_le_card hsub).trans (hi i j h a b)
          omega
        subst j
        have hn : u.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x, hx⟩ := hn
        have hab : a = b := ((Finset.mem_filter.mp (hu.1 hx)).2).symm.trans
          ((Finset.mem_filter.mp (hv.1 hx)).2)
        subst b
        rfl
    simpa [all, Finset.card_sigma, hc, nsmul_eq_mul, mul_assoc] using hcard
