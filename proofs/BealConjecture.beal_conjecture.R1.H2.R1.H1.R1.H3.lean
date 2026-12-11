import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1.H3 := by
  intro a b _ _ _ _ _ _ _ hab h he
  rw [← he, Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b] at h
  obtain ⟨ha,hb⟩ : a % 13 = 0 ∧ b % 13 = 0 := (by decide : ∀ x y : Fin 13,
    let r := (x.val ^ 4 % 13 + y.val ^ 4 % 13) % 13; (r = 0 ∨ r = 7 ∨ r = 8 ∨ r = 11) → x.val = 0 ∧ y.val = 0)
    ⟨a % 13, by omega⟩ ⟨b % 13, by omega⟩ h
  have := Nat.dvd_gcd (by omega : 13 ∣ a) (by omega : 13 ∣ b)
  change a.gcd b = 1 at hab
  omega
