import OMAStatements.S_oeis_a224481
import Mathlib

namespace OMA.R_oeis_a224481_R1

def H1 : Prop :=
  Set.InjOn (fun m : ℕ => 6 * m + 2) {m : ℕ | 1 ≤ m ∧ (36 * m ^ 2 + 24 * m - 31).Prime ∧ (36 * m ^ 2 + 24 * m - 29).Prime} ∧
    ∀ m : ℕ, 1 ≤ m →
      0 < 6 * m + 2 ∧
      (6 * m + 2) ^ 2 - 35 = 36 * m ^ 2 + 24 * m - 31 ∧
      (6 * m + 2) ^ 2 - 33 = 36 * m ^ 2 + 24 * m - 29

def H2 : Prop :=
  Set.Infinite {m : ℕ | 1 ≤ m ∧ (36 * m ^ 2 + 24 * m - 31).Prime ∧ (36 * m ^ 2 + 24 * m - 29).Prime}

lemma mod6_twin_avg_subset (h1 : H1) :
    (fun m : ℕ => 6 * m + 2) ''
        {m : ℕ | 1 ≤ m ∧ (36 * m ^ 2 + 24 * m - 31).Prime ∧ (36 * m ^ 2 + 24 * m - 29).Prime} ⊆
      {x : ℕ | 0 < x ∧ (x ^ 2 - 35).Prime ∧ (x ^ 2 - 33).Prime} := by
  rintro x ⟨m, ⟨hm, hp1, hp2⟩, rfl⟩
  rcases h1.2 m hm with ⟨hpos, he1, he2⟩
  exact ⟨hpos, he1.symm ▸ hp1, he2.symm ▸ hp2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224481.main := by
  intro h1 h2
  exact (h2.image h1.1).mono (mod6_twin_avg_subset h1)

end OMA.R_oeis_a224481_R1
