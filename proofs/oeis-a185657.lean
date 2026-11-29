import OMAStatements.S_oeis_a185657

open OMA.S_oeis_a185657

theorem OMA.solution : type_of% @OMA.S_oeis_a185657.main := by
  intro n hn
  have hmod : (n^2+n+41) % 43 = 0 := Nat.mod_eq_zero_of_dvd hn.2.1
  have hm : ((n%43)^2+n%43+41)%43 = (n^2+n+41)%43 := by
    simp [pow_two, Nat.add_mod, Nat.mul_mod]
  have checked : ∀ r : Fin 43, (r.val^2+r.val+41)%43 = 0 → r.val = 1 ∨ r.val = 41 := by
    decide +kernel
  exact checked ⟨n%43, Nat.mod_lt _ (by decide)⟩ (hm.trans hmod)