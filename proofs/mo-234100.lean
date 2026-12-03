import OMAStatements.S_mo_234100

namespace OMA.P_mo_234100
open OMA.S_mo_234100

theorem solution : ∀ p : ℕ, 1 < p →
    (∀ B : ℕ, B < p → ¬ ∃ a : ℕ, 1 ≤ a ∧ a ≤ B ∧ (a : ZMod p) = 0) ∧
    (p : ZMod p) = 0 ∧ (1 : ZMod p) ≠ 0 := by
  intro p hp
  have : NeZero p := ⟨by omega⟩
  refine ⟨fun B hB => ?_, ZMod.natCast_self p, ?_⟩
  · rintro ⟨a, ha1, haB, ha0⟩
    have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp ha0
    have hle : p ≤ a := Nat.le_of_dvd (by omega) hdvd
    omega
  · intro h1
    have hdvd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using h1)
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hdvd
    omega

end OMA.P_mo_234100

theorem OMA.solution : type_of% @OMA.S_mo_234100.main := OMA.P_mo_234100.solution
