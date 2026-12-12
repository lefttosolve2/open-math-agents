import OMAStatements.S_mo_484782

theorem OMA.solution : type_of% @OMA.S_mo_484782.main := by
  intro n g
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    dsimp [OMA.S_mo_484782.neighbor] at hij
    have hsw : Equiv.swap i.castSucc (Fin.last n) = Equiv.swap j.castSucc (Fin.last n) :=
      mul_right_cancel hij
    have hne_i : i.castSucc ≠ Fin.last n := Fin.castSucc_lt_last i |>.ne
    have hne_j : j.castSucc ≠ Fin.last n := Fin.castSucc_lt_last j |>.ne
    have hev := Equiv.ext_iff.mp hsw i.castSucc
    rw [Equiv.swap_apply_left] at hev
    by_contra hne
    have hij_ne : i.castSucc ≠ j.castSucc := fun h => hne (Fin.castSucc_injective n h)
    rw [Equiv.swap_apply_of_ne_of_ne hij_ne hne_i] at hev
    exact hne_i hev.symm
  · intro i
    have hne_i : i.castSucc ≠ Fin.last n := Fin.castSucc_lt_last i |>.ne
    refine ⟨?_, ?_⟩
    · intro h
      dsimp [OMA.S_mo_484782.neighbor] at h
      have h1 : Equiv.swap i.castSucc (Fin.last n) = 1 := mul_eq_right.mp h
      have hev := Equiv.ext_iff.mp h1 i.castSucc
      simp [Equiv.swap_apply_left] at hev
      exact hne_i hev.symm
    · dsimp [OMA.S_mo_484782.neighbor]
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  · dsimp [OMA.S_mo_484782.lap, OMA.S_mo_484782.parity, OMA.S_mo_484782.neighbor]
    have hterm : ∀ i : Fin n,
        (Equiv.Perm.sign g : ℤ) - (Equiv.Perm.sign (Equiv.swap i.castSucc (Fin.last n) * g) : ℤ) =
          2 * (Equiv.Perm.sign g : ℤ) := by
      intro i
      have hne_i : i.castSucc ≠ Fin.last n := Fin.castSucc_lt_last i |>.ne
      rw [map_mul, Equiv.Perm.sign_swap hne_i]
      simp only [Units.val_mul, Units.val_neg, Units.val_one]
      ring
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
