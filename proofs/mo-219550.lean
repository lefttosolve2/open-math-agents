import OMAStatements.S_mo_219550

namespace OMA.P_mo_219550
open OMA.S_mo_219550

theorem solution :
    (∀ d : ℕ, Even d → (5+d).Prime → (7+d).Prime → 6 ∣ d) ∧
    (5+6 : ℕ).Prime ∧ (7+6 : ℕ).Prime ∧ (11+6 : ℕ).Prime := by
  refine ⟨fun d hd h5 h7 => ?_, by decide, by decide, by decide⟩
  obtain ⟨k, rfl⟩ := hd
  have hmod : (k + k) % 3 = 0 := by
    by_contra hne
    have hcases : (k + k) % 3 = 1 ∨ (k + k) % 3 = 2 := by omega
    rcases hcases with h1 | h2
    · have h3dvd : 3 ∣ 5 + (k + k) := by omega
      have h3eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) h5).mp h3dvd
      omega
    · have h3dvd : 3 ∣ 7 + (k + k) := by omega
      have h3eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) h7).mp h3dvd
      omega
  omega

end OMA.P_mo_219550

theorem OMA.solution : type_of% @OMA.S_mo_219550.main := OMA.P_mo_219550.solution
