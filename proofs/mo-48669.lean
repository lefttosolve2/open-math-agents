import OMAStatements.S_mo_48669

theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  by_cases hp₂ : p = 2
  · exact Or.inl hp₂
  · right
    obtain ⟨m,hm⟩ := hp.odd_of_ne_two hp₂
    have hcast : ((p:ℤ) : ZMod 2) = ((1:ℤ) : ZMod 2) := by
      rw [ZMod.intCast_eq_intCast_iff']
      omega
    let g : ℤ →+* ZMod 2 := Int.castRingHom _
    have hval : g (f.eval (p:ℤ)) = g (f.eval 1) := by
      rw [← f.eval₂_hom g, ← f.eval₂_hom g]
      exact congrArg (f.eval₂ g) hcast
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval 1) 2).2 he
    have hzq : ((q:ℤ) : ZMod 2) = 0 := by
      rw [← h]
      exact hval.trans hz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (q:ℤ) 2).1 hzq
    have hd' : 2 ∣ q := by exact_mod_cast hd
    rcases (Nat.dvd_prime hq).1 hd' with hn | hn
    · omega
    · exact hn.symm