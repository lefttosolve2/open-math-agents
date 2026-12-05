import OMAStatements.S_mo_381972
import Mathlib

/-!
`D X = ℕ × X`. Functoriality is definitional. The sum equivalence is `Equiv.prodSumDistrib`.
The Leibniz equivalence splits the natural number by parity: even `2m` goes left with `m`,
odd `2m+1` goes right with `m`; the maps never touch the natural number, so both are natural.
Finally `D PUnit` is inhabited, so there is no map from it to `Empty`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_381972.main := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, ⟨fun X Y => Equiv.prodSumDistrib ℕ X Y, ?_⟩, ⟨fun X Y =>
    { toFun := fun q : ℕ × (X × Y) => if q.1 % 2 = 0 then Sum.inl ((q.1 / 2, q.2.1), q.2.2)
        else Sum.inr (q.2.1, (q.1 / 2, q.2.2))
      invFun := Sum.elim (fun r : (ℕ × X) × Y => (2 * r.1.1, r.1.2, r.2))
        (fun r : X × (ℕ × Y) => (2 * r.2.1 + 1, r.1, r.2.2))
      left_inv := by
        rintro ⟨n, x, y⟩
        by_cases h : n % 2 = 0
        · show Sum.elim _ _ (if n % 2 = 0 then Sum.inl ((n / 2, x), y)
            else Sum.inr (x, (n / 2, y))) = (n, x, y)
          rw [if_pos h]
          show (2 * (n / 2), x, y) = (n, x, y)
          rw [show 2 * (n / 2) = n by omega]
        · show Sum.elim _ _ (if n % 2 = 0 then Sum.inl ((n / 2, x), y)
            else Sum.inr (x, (n / 2, y))) = (n, x, y)
          rw [if_neg h]
          show (2 * (n / 2) + 1, x, y) = (n, x, y)
          rw [show 2 * (n / 2) + 1 = n by omega]
      right_inv := by
        rintro (⟨⟨m, x⟩, y⟩ | ⟨x, ⟨m, y⟩⟩)
        · show (if 2 * m % 2 = 0 then Sum.inl ((2 * m / 2, x), y)
            else Sum.inr (x, (2 * m / 2, y))) = Sum.inl ((m, x), y)
          rw [if_pos (by omega), show 2 * m / 2 = m by omega]
        · show (if (2 * m + 1) % 2 = 0 then Sum.inl (((2 * m + 1) / 2, x), y)
            else Sum.inr (x, ((2 * m + 1) / 2, y))) = Sum.inr (x, (m, y))
          rw [if_neg (by omega), show (2 * m + 1) / 2 = m by omega] }, ?_⟩, ?_⟩
  · rintro X Y X' Y' f g ⟨n, x | y⟩ <;> rfl
  · rintro X Y X' Y' f g ⟨n, x, y⟩
    show (if n % 2 = 0 then _ else _) = Sum.map _ _ (if n % 2 = 0 then _ else _)
    split_ifs <;> rfl
  · intro h
    obtain ⟨f, -, -⟩ := h Empty
    exact (f ((0 : ℕ), PUnit.unit)).elim
