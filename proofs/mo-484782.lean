import OMAStatements.S_mo_484782

theorem OMA.solution : type_of% @OMA.S_mo_484782.main := by
  intro n g
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp only [OMA.S_mo_484782.neighbor] at hij
    have hsw : Equiv.swap i.castSucc (Fin.last n) = Equiv.swap j.castSucc (Fin.last n) :=
      mul_right_cancel hij
    have hval := Equiv.Perm.congr_fun hsw (Fin.last n)
    simp only [Equiv.swap_apply_right] at hval
    exact Fin.castSucc_injective n hval
  · intro i
    constructor
    · intro h
      simp only [OMA.S_mo_484782.neighbor] at h
      have hsw : Equiv.swap i.castSucc (Fin.last n) = 1 := by
        simpa using congrArg (· * g⁻¹) h
      have hval := Equiv.Perm.congr_fun hsw (Fin.last n)
      simp only [Equiv.swap_apply_right, Equiv.Perm.one_apply] at hval
      exact (Fin.castSucc_lt_last i).ne hval
    · simp [OMA.S_mo_484782.neighbor, ← mul_assoc]
  · simp only [OMA.S_mo_484782.lap, OMA.S_mo_484782.parity, OMA.S_mo_484782.neighbor, map_mul]
    have hterm : ∀ i : Fin n,
        (Equiv.Perm.sign g : ℤ) -
          ((Equiv.Perm.sign (Equiv.swap i.castSucc (Fin.last n)) * Equiv.Perm.sign g : ℤˣ) : ℤ) =
        2 * (Equiv.Perm.sign g : ℤ) := fun i => by
      rw [Equiv.Perm.sign_swap (Fin.castSucc_lt_last i).ne, Units.val_mul]
      simp
      ring
    simp_rw [hterm]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
