import OMAReductions.R_Fermat_fermat_number_are_composite_R1_H2_R2

namespace OMA.FermatH1

def sqMod : ℕ → ℕ → ℕ
  | 0, d => 2 % d
  | k + 1, d =>
    let r := sqMod k d
    (r * r) % d

theorem sqMod_eq (n d : ℕ) : sqMod n d = 2 ^ (2 ^ n) % d := by
  induction n with
  | zero => simp [sqMod]
  | succ k ih =>
    simp only [sqMod, ih]
    rw [← Nat.mul_mod, ← pow_two, ← pow_mul, mul_comm (2 ^ k) 2, ← pow_succ']

theorem check_case (n d : ℕ) (h2 : 2 ≤ d) (h128 : d < 2 ^ 128) (hsq : sqMod n d = d - 1) :
    ∃ d : ℕ, 2 ≤ d ∧ d < 2 ^ 128 ∧ 2 ^ (2 ^ n) % d = d - 1 :=
  ⟨d, h2, h128, by rw [← sqMod_eq]; exact hsq⟩

end OMA.FermatH1

theorem OMA.solution : OMA.R_Fermat_fermat_number_are_composite_R1_H2_R2.H1 := by
  intro n h21 h32 h24
  interval_cases n
  · exact OMA.FermatH1.check_case 21 4485296422913 (by decide) (by decide) (by decide)
  · exact OMA.FermatH1.check_case 22 64658705994591851009055774868504577 (by decide) (by decide) (by decide)
  · exact OMA.FermatH1.check_case 23 167772161 (by decide) (by decide) (by decide)
  · exact absurd rfl h24
  · exact OMA.FermatH1.check_case 25 25991531462657 (by decide) (by decide) (by decide)
  · exact OMA.FermatH1.check_case 26 76861124116481 (by decide) (by decide) (by decide)
  · exact OMA.FermatH1.check_case 27 151413703311361 (by decide) (by decide) (by decide)
  · exact OMA.FermatH1.check_case 28 1766730974551267606529 (by decide) (by decide) (by decide)
  · exact OMA.FermatH1.check_case 29 2405286912458753 (by decide) (by decide) (by decide)
  · exact OMA.FermatH1.check_case 30 640126220763137 (by decide) (by decide) (by decide)
  · exact OMA.FermatH1.check_case 31 46931635677864055013377 (by decide) (by decide) (by decide)
  · exact OMA.FermatH1.check_case 32 25409026523137 (by decide) (by decide) (by decide)
