import OMAStatements.S_mo_287746

/-!
* If `b = b² x = y b²`, put `e = b x`. Then `e = y b`, `e b = b = b e`, `e² = e`, and `c = e x e`
  satisfies `e c = c = c e`, `b c = e` and `c b = e x b = y (b x) b = y b = e`: `b` is a unit of the
  local monoid at `e`.
* Conversely, if `b c = e = c b` with `e b = b = b e`, then `b = b² c = c b²`.
* An idempotent `b` satisfies `b = b² b = b b²`.
* In the group `{1, -1}` the element `-1` is its own inverse, which is strongly regular, and its
  only inverse; it is not idempotent.
-/

open OMA.S_mo_287746

namespace MO287746

theorem lu_of {S : Type*} [Semigroup S] (b x e : S) (he : e * e = e) (heb : e * b = b)
    (hbe : b * e = b) (hbx : b * x = e) (hexb : e * x * b = e) : LocalUnit b := by
  refine ⟨e, e * x * e, he, heb, hbe, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, he]
  · rw [mul_assoc, he]
  · rw [← mul_assoc, ← mul_assoc, hbe, hbx, he]
  · rw [mul_assoc, heb]
    exact hexb

theorem sr_to_lu {S : Type*} [Semigroup S] {b : S} (h : StronglyRegular b) : LocalUnit b := by
  obtain ⟨x, y, hx, hy⟩ := h
  have E1 : b * x = y * b :=
    calc b * x = y * (b * b) * x := by rw [← hy]
      _ = y * (b * b * x) := mul_assoc _ _ _
      _ = y * b := by rw [← hx]
  have E2 : b * (b * x) = b := by rw [← mul_assoc, ← hx]
  have E3 : b * x * b = b :=
    calc b * x * b = y * b * b := by rw [E1]
      _ = y * (b * b) := mul_assoc _ _ _
      _ = b := hy.symm
  have Ee : b * x * (b * x) = b * x := by rw [← mul_assoc, E3]
  have hexb : b * x * x * b = b * x :=
    calc b * x * x * b = y * b * x * b := by rw [E1]
      _ = y * (b * x * b) := by rw [mul_assoc y b x, mul_assoc y (b * x) b]
      _ = y * b := by rw [E3]
      _ = b * x := E1.symm
  exact lu_of b x (b * x) Ee E3 E2 rfl hexb

theorem lu_to_sr {S : Type*} [Semigroup S] {b : S} (h : LocalUnit b) : StronglyRegular b := by
  obtain ⟨e, c, -, heb, hbe, -, -, hbc, hcb⟩ := h
  refine ⟨c, c, ?_, ?_⟩
  · rw [mul_assoc, hbc, hbe]
  · rw [← mul_assoc, hcb, heb]

theorem idem_sr {S : Type*} [Semigroup S] {b : S} (h : b * b = b) : StronglyRegular b :=
  ⟨b, b, by rw [h, h], by rw [h, h]⟩

theorem partC : ∃ (S : Type) (_ : Semigroup S) (a : S),
    (∃ b, MutualInverses a b ∧ StronglyRegular b) ∧ ¬ ∃ b, MutualInverses a b ∧ b * b = b := by
  refine ⟨ℤˣ, inferInstance, -1, ⟨-1, ⟨by decide, by decide⟩, -1, -1, by decide, by decide⟩, ?_⟩
  rintro ⟨b, ⟨h1, -⟩, h2⟩
  rcases Int.units_eq_one_or b with rfl | rfl
  · revert h1
    decide
  · revert h2
    decide

end MO287746

open MO287746 in
theorem OMA.solution : type_of% @OMA.S_mo_287746.main :=
  ⟨fun _ _ _ => ⟨⟨fun ⟨b, hm, hs⟩ => ⟨b, hm, sr_to_lu hs⟩, fun ⟨b, hm, hl⟩ => ⟨b, hm, lu_to_sr hl⟩⟩,
    fun ⟨b, hm, hb⟩ => ⟨b, hm, idem_sr hb⟩⟩, partC⟩
