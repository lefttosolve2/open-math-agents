import OMAStatements.S_oeis_a396060
import Mathlib

namespace OMA.R_oeis_a396060_R1

def H1 : Prop :=
  Set.InjOn (fun k : ℕ => 6 * k) {k : ℕ | 1 ≤ k ∧ (36 * k ^ 2 + 1).Prime ∧ (36 * k ^ 2 - 6 * k + 1).Prime} ∧
    ∀ k : ℕ, 1 ≤ k →
      (6 * k) ^ 2 + 1 = 36 * k ^ 2 + 1 ∧
      (6 * k) ^ 2 - 6 * k + 1 = 36 * k ^ 2 - 6 * k + 1

def H2 : Prop :=
  Set.Infinite {k : ℕ | 1 ≤ k ∧ (36 * k ^ 2 + 1).Prime ∧ (36 * k ^ 2 - 6 * k + 1).Prime}

lemma mod6_cyclotomic_pair_subset (h1 : H1) :
    (fun k : ℕ => 6 * k) ''
        {k : ℕ | 1 ≤ k ∧ (36 * k ^ 2 + 1).Prime ∧ (36 * k ^ 2 - 6 * k + 1).Prime} ⊆
      {m : ℕ | (m ^ 2 + 1).Prime ∧ (m ^ 2 - m + 1).Prime} := by
  rintro m ⟨k, ⟨hk, hp1, hp2⟩, rfl⟩
  rcases h1.2 k hk with ⟨he1, he2⟩
  exact ⟨he1.symm ▸ hp1, he2.symm ▸ hp2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396060.main := by
  intro h1 h2
  exact (h2.image h1.1).mono (mod6_cyclotomic_pair_subset h1)

end OMA.R_oeis_a396060_R1
