import OMAStatements.S_mo_351377

open OMA.S_mo_351377

theorem OMA.solution : type_of% @OMA.S_mo_351377.main := by
  intro G H M _ _ _ _ π hπ
  constructor
  · intro hinfl z hz k hk
    obtain ⟨w, hw, a, ha⟩ := hinfl z hz
    have h1 : w 1 = 0 := by
      have h : w 1 = w 1 + w 1 := by simpa using hw 1 1
      exact add_left_cancel (by simpa using h.symm : w 1 + w 1 = w 1 + 0)
    simpa [hk, h1] using ha k
  · intro hvan z hz
    have hconst (g h : G) (he : π g = π h) : z g = z h := by
      have hk : π (g⁻¹ * h) = 1 := by simp [he]
      have hprod := hz g (g⁻¹ * h)
      rw [hvan z hz _ hk, smul_zero, add_zero, ← mul_assoc, mul_inv_cancel, one_mul] at hprod
      exact hprod.symm
    let s := Function.surjInv hπ
    have hs : Function.RightInverse s π := Function.rightInverse_surjInv hπ
    let w : H → M := z ∘ s
    have hw (g : G) : w (π g) = z g := hconst _ _ (hs _)
    refine ⟨w, ?_, 0, fun g => by simp [hw g]⟩
    intro a b
    have ha : π (s a) = a := hs a
    have hb : π (s b) = b := hs b
    change w (a * b) = z (s a) + a • z (s b)
    calc
      w (a * b) = w (π (s a * s b)) := by rw [map_mul, ha, hb]
      _ = z (s a) + a • z (s b) := by rw [hw, hz, ha]
