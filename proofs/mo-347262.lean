import OMAStatements.S_mo_347262
open OMA.S_mo_347262
namespace OMAAux_S_mo_347262

theorem main_aux : ∀ M : ℕ,
    (∀ x : Triple, Atom M x ↔ x ∈ generators M) ∧
    (generators M).card = M+1  := by
  intro M
  have mem : ∀ x : OMA.S_mo_347262.Triple, x ∈ OMA.S_mo_347262.generators M ↔ x.1 + x.2.1 = M ∧ x.2.2 = 1 := by
    rintro ⟨a, b, c⟩
    simp only [OMA.S_mo_347262.generators, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, rfl, rfl, rfl⟩
      exact ⟨by omega, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨a, by omega, rfl, by omega, rfl⟩
  refine ⟨fun x => ?_, ?_⟩
  swap
  · unfold OMA.S_mo_347262.generators
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h
    exact (Prod.mk.injEq _ _ _ _ ▸ h).1
  obtain ⟨a, b, c⟩ := x
  rw [mem]
  unfold OMA.S_mo_347262.Atom OMA.S_mo_347262.Balanced
  constructor
  · rintro ⟨bal, ne, atom⟩
    dsimp only at bal ⊢
    have c0 : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at bal
      apply ne
      simp only [Prod.mk_eq_zero]
      exact ⟨by omega, by omega, trivial⟩
    by_cases c1 : c = 1
    · subst c1
      exact ⟨by omega, rfl⟩
    exfalso
    have big : M ≤ a + b := by
      rw [bal]
      exact Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero c0)
    set i := min a M with hi
    have e : M * c = M * (c - 1) + M := by
      conv_lhs => rw [show c = (c - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    rcases atom (i, M - i, 1) (a - i, b - (M - i), c - 1)
      (by show i + (M - i) = M * 1; omega)
      (by show (a - i) + (b - (M - i)) = M * (c - 1); omega)
      (by
        show (i + (a - i), (M - i) + (b - (M - i)), 1 + (c - 1)) = (a, b, c)
        simp only [Prod.mk.injEq]
        exact ⟨by omega, by omega, by omega⟩) with h | h
    · simp only [Prod.mk_eq_zero] at h
      exact one_ne_zero h.2.2
    · simp only [Prod.mk_eq_zero] at h
      omega
  · rintro ⟨h, hc⟩
    dsimp only at h hc
    subst hc
    refine ⟨by show a + b = M * 1; omega, by simp [Prod.mk_eq_zero], ?_⟩
    rintro ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ hu hv e
    change (u1 + v1, u2 + v2, u3 + v3) = (a, b, 1) at e
    simp only [Prod.mk.injEq] at e
    dsimp only at hu hv
    simp only [Prod.mk_eq_zero]
    rcases show u3 = 0 ∨ v3 = 0 by omega with z | z
    · left
      rw [z, mul_zero] at hu
      exact ⟨by omega, by omega, z⟩
    · right
      rw [z, mul_zero] at hv
      exact ⟨by omega, by omega, z⟩
end OMAAux_S_mo_347262

theorem OMA.solution : type_of% @OMA.S_mo_347262.main := by exact @OMAAux_S_mo_347262.main_aux
