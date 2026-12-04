import OMAStatements.S_mo_330474

namespace OMA.P_mo_330474

open OMA.S_mo_330474

theorem solution : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
    (∀ m n : ℤ, (a*m-b*n)^2+(b*m+a*n)^2=(a^2+b^2)*(m^2+n^2)) ∧
    (∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) →
      a^2+b^2 ≤ (a*m-b*n)^2+(b*m+a*n)^2) ∧
    (∀ m n : ℤ, a*m-b*n=0 → b*m+a*n=0 → m=0 ∧ n=0) := by
  intro a b hab
  have hsq_pos : ∀ k : ℤ, k ≠ 0 → 1 ≤ k ^ 2 := fun k hk => by
    rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
  have hab_pos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · linarith [hsq_pos a ha, sq_nonneg b]
    · linarith [hsq_pos b hb, sq_nonneg a]
  refine ⟨fun m n => by ring, fun m n hmn => ?_, fun m n h1 h2 => ?_⟩
  · have hmn_ge : 1 ≤ m ^ 2 + n ^ 2 := by
      rcases hmn with hm | hn
      · linarith [hsq_pos m hm, sq_nonneg n]
      · linarith [hsq_pos n hn, sq_nonneg m]
    have hid : (a * m - b * n) ^ 2 + (b * m + a * n) ^ 2 = (a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) := by ring
    nlinarith
  · have h3 : (a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) = 0 := by nlinarith
    have h4 : m ^ 2 + n ^ 2 = 0 := by nlinarith
    constructor <;> nlinarith

end OMA.P_mo_330474

theorem OMA.solution : type_of% @OMA.S_mo_330474.main := OMA.P_mo_330474.solution
