import OMAStatements.S_oeis_a055469
import Mathlib

namespace OMA.R_oeis_a055469_R1

def H1 : Prop :=
  Set.InjOn (fun k : ℕ => k * (k + 1) / 2 + 1) {k : ℕ | 1 ≤ k ∧ (k * (k + 1) / 2 + 1).Prime}

def H2 : Prop :=
  Set.Infinite {k : ℕ | 1 ≤ k ∧ (k * (k + 1) / 2 + 1).Prime}

lemma central_poly_image_subset :
    (fun k : ℕ => k * (k + 1) / 2 + 1) '' {k : ℕ | 1 ≤ k ∧ (k * (k + 1) / 2 + 1).Prime} ⊆
      {p : ℕ | p.Prime ∧ ∃ k : ℕ, p = k * (k + 1) / 2 + 1} := by
  rintro p ⟨k, ⟨_hk, hp⟩, rfl⟩
  exact ⟨hp, k, rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055469.main := by
  intro h1 h2
  exact (h2.image h1).mono central_poly_image_subset

end OMA.R_oeis_a055469_R1
