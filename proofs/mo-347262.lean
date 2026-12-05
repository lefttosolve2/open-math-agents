import OMAStatements.S_mo_347262
import Mathlib

/-!
A generator `(i, M - i, 1)` is balanced and nonzero, and in a decomposition into two balanced
triples one of them has third coordinate `0`, hence is zero. Conversely a balanced nonzero
triple `(a, b, c)` has `c ≥ 1`, and a generator `(a', M - a', 1)` with `a' ≤ a` and
`M - a' ≤ b` can be split off (take `a' = a` if `a ≤ M`, else `a' = M`); if the triple is an
atom the remainder is zero, so the triple is that generator. The generators are the images of
`0, ..., M` under an injective map.
-/

theorem OMA.solution : type_of% @OMA.S_mo_347262.main := by
  intro M
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c⟩
    constructor
    · rintro ⟨hbal, hne, hatom⟩
      have hbal' : a + b = M * c := hbal
      have hc : c ≠ 0 := by
        rintro rfl
        have h0 : a = 0 ∧ b = 0 := by constructor <;> omega
        exact hne (Prod.ext h0.1 (Prod.ext h0.2 rfl))
      have hmul : M * (c - 1) = M * c - M := Nat.mul_sub_one M c
      have hMc : M ≤ M * c := Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero hc)
      by_cases ha : a ≤ M
      · have h := hatom (a, M - a, 1) (0, b - (M - a), c - 1)
          (show a + (M - a) = M * 1 by omega)
          (show 0 + (b - (M - a)) = M * (c - 1) by omega)
          (show (a + 0, M - a + (b - (M - a)), 1 + (c - 1)) = (a, b, c) by
            rw [Prod.mk.injEq, Prod.mk.injEq]
            exact ⟨by omega, by omega, by omega⟩)
        rcases h with h | h
        · exact absurd (congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h : (1 : ℕ) = 0) one_ne_zero
        · have h2 : b - (M - a) = 0 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) h
          have h3 : c - 1 = 0 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h
          unfold OMA.S_mo_347262.generators
          rw [Finset.mem_image]
          refine ⟨a, Finset.mem_range.mpr (by omega), ?_⟩
          show (a, M - a, 1) = (a, b, c)
          rw [Prod.mk.injEq, Prod.mk.injEq]
          have hc1 : c = 1 := by omega
          subst hc1
          exact ⟨rfl, by omega, rfl⟩
      · exfalso
        have h := hatom (M, 0, 1) (a - M, b, c - 1)
          (show M + 0 = M * 1 by omega)
          (show a - M + b = M * (c - 1) by omega)
          (show (M + (a - M), 0 + b, 1 + (c - 1)) = (a, b, c) by
            rw [Prod.mk.injEq, Prod.mk.injEq]
            exact ⟨by omega, by omega, by omega⟩)
        rcases h with h | h
        · exact absurd (congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h : (1 : ℕ) = 0) one_ne_zero
        · have h2 : a - M = 0 := congrArg (fun t : ℕ × ℕ × ℕ => t.1) h
          omega
    · intro hx
      unfold OMA.S_mo_347262.generators at hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, hi, hix⟩ := hx
      rw [Finset.mem_range] at hi
      have hix' : (i, M - i, 1) = (a, b, c) := hix
      rw [Prod.mk.injEq, Prod.mk.injEq] at hix'
      obtain ⟨rfl, rfl, rfl⟩ := hix'
      unfold OMA.S_mo_347262.Atom
      refine ⟨?_, ?_, ?_⟩
      · show i + (M - i) = M * 1
        omega
      · intro h
        exact absurd (congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h : (1 : ℕ) = 0) one_ne_zero
      · rintro ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ hu hv huv
        have hu' : u1 + u2 = M * u3 := hu
        have hv' : v1 + v2 = M * v3 := hv
        have h' : (u1 + v1, u2 + v2, u3 + v3) = (i, M - i, 1) := huv
        rw [Prod.mk.injEq, Prod.mk.injEq] at h'
        obtain ⟨-, -, h3⟩ := h'
        rcases Nat.eq_zero_or_pos u3 with hz | hz
        · left
          subst hz
          have h0 : u1 = 0 ∧ u2 = 0 := by constructor <;> omega
          exact Prod.ext h0.1 (Prod.ext h0.2 rfl)
        · right
          have hv3 : v3 = 0 := by omega
          subst hv3
          have h0 : v1 = 0 ∧ v2 = 0 := by constructor <;> omega
          exact Prod.ext h0.1 (Prod.ext h0.2 rfl)
  · unfold OMA.S_mo_347262.generators
    rw [Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj h).1), Finset.card_range]
