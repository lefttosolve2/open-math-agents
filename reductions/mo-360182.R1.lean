import OMAStatements.S_mo_360182
import Mathlib

namespace OMA.R_mo_360182_R1

def H1 : Prop :=
  Function.Injective (fun x : ℕ => x ^ 2 + x + 1) ∧
    ∀ x : ℕ, 0 < x → x ^ 2 + x + 1 = x ^ 2 + (x + 1) * 1 ^ 2

def H2 : Prop :=
  Set.Infinite {x : ℕ | 0 < x ∧ (x ^ 2 + x + 1).Prime}

lemma sun_image_subset (h1 : H1) :
    (fun x : ℕ => x ^ 2 + x + 1) '' {x : ℕ | 0 < x ∧ (x ^ 2 + x + 1).Prime} ⊆
      {p : ℕ | p.Prime ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ p = x ^ 2 + (x + y) * y ^ 2} := by
  rintro p ⟨x, ⟨hx, hp⟩, rfl⟩
  exact ⟨hp, x, 1, hx, Nat.zero_lt_one, h1.2 x hx⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_360182.main := by
  intro h1 h2
  exact (h2.image h1.1.injOn).mono (sun_image_subset h1)

end OMA.R_mo_360182_R1
