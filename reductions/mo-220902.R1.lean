import OMAStatements.S_mo_220902
import Mathlib

namespace OMA.R_mo_220902_R1

def H1 : Prop :=
  Set.InjOn (fun m : ℕ => 4 * m ^ 2 + 4 * m - 7) {m : ℕ | 2 ≤ m ∧ (4 * m ^ 2 + 4 * m - 7).Prime} ∧
    ∀ m : ℕ, 2 ≤ m → ((4 * m ^ 2 + 4 * m - 7 : ℕ) : ℤ) = (2 * (m : ℤ) + 1) ^ 2 - 2 ^ (2 * 1 + 1)

def H2 : Prop :=
  Set.Infinite {m : ℕ | 2 ≤ m ∧ (4 * m ^ 2 + 4 * m - 7).Prime}

lemma rn_image_subset (h1 : H1) :
    (fun m : ℕ => 4 * m ^ 2 + 4 * m - 7) '' {m : ℕ | 2 ≤ m ∧ (4 * m ^ 2 + 4 * m - 7).Prime} ⊆
      {p : ℕ | p.Prime ∧ ∃ m s : ℕ, 1 ≤ m ∧ 1 ≤ s ∧ (p : ℤ) = (2 * (m : ℤ) + 1) ^ 2 - 2 ^ (2 * s + 1)} := by
  rintro p ⟨m, ⟨hm, hp⟩, rfl⟩
  exact ⟨hp, m, 1, by omega, le_rfl, h1.2 m hm⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_220902.main := by
  intro h1 h2
  exact (h2.image h1.1).mono (rn_image_subset h1)

end OMA.R_mo_220902_R1
