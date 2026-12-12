import OMAStatements.S_oeis_a066649
import Mathlib

namespace OMA.R_oeis_a066649_R1

def H1 : Prop :=
  Function.Injective (fun a : ℕ => a ^ 2 + 8) ∧
    ∀ a : ℕ, 0 < a → a ^ 2 + 8 = a ^ 2 + 2 ^ 3

def H2 : Prop :=
  Set.Infinite {a : ℕ | 0 < a ∧ (a ^ 2 + 8).Prime}

lemma merikoski_image_subset (h1 : H1) :
    (fun a : ℕ => a ^ 2 + 8) '' {a : ℕ | 0 < a ∧ (a ^ 2 + 8).Prime} ⊆
      {p : ℕ | p.Prime ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = a ^ 2 + b ^ 3} := by
  rintro p ⟨a, ⟨ha, hp⟩, rfl⟩
  exact ⟨hp, a, 2, ha, by norm_num, h1.2 a ha⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066649.main := by
  intro h1 h2
  exact (h2.image h1.1.injOn).mono (merikoski_image_subset h1)

end OMA.R_oeis_a066649_R1
