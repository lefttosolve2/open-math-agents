import OMAStatements.S_mo_239731

namespace OMA.P_mo_239731
open OMA.S_mo_239731

theorem solution : ∀ a b c : ℕ, Nat.Coprime b c →
    Nat.gcd (Nat.gcd a (2 * b)) c = Nat.gcd a (Nat.gcd 2 c) ∧
    (Nat.Coprime 2 c → Nat.gcd (Nat.gcd a (2 * b)) c = 1) := by
  intro a b c hbc
  have hgcd : Nat.gcd (2 * b) c = Nat.gcd 2 c := by
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · have h1 : Nat.gcd (2 * b) c ∣ 2 * b := Nat.gcd_dvd_left _ _
        have h2 : Nat.gcd (2 * b) c ∣ c := Nat.gcd_dvd_right _ _
        have hcop : Nat.Coprime (Nat.gcd (2 * b) c) b := hbc.symm.coprime_dvd_left h2
        exact hcop.dvd_of_dvd_mul_right h1
      · exact Nat.gcd_dvd_right _ _
    · apply Nat.dvd_gcd
      · exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) b
      · exact Nat.gcd_dvd_right _ _
  have h1 : Nat.gcd (Nat.gcd a (2 * b)) c = Nat.gcd a (Nat.gcd 2 c) := by
    rw [Nat.gcd_assoc, hgcd]
  refine ⟨h1, fun h2c => ?_⟩
  rw [h1, h2c.gcd_eq_one, Nat.gcd_one_right]

end OMA.P_mo_239731

theorem OMA.solution : type_of% @OMA.S_mo_239731.main := OMA.P_mo_239731.solution
