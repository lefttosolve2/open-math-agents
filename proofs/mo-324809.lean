import OMAStatements.S_mo_324809

open OMA.S_mo_324809 Set

theorem OMA.solution : type_of% @OMA.S_mo_324809.main := by
  intro m n
  let B : Set (ℤ × (Fin n → ℤ)) :=
    {x | -m ≤ x.1 ∧ x.1 ≤ -1 ∧ ∀ i, 1 + x.1 ≤ x.2 i ∧ x.2 i ≤ m + x.1}
  let S : Sublattice (ℤ × (Fin n → ℤ)) :=
    { carrier := B
      supClosed' := by
        rintro ⟨x, us⟩ ⟨h₁, h₂, hu⟩ ⟨y, vs⟩ ⟨h₃, h₄, hv⟩
        refine ⟨le_max_of_le_left h₁, max_le h₂ h₄, fun i => ?_⟩
        change 1 + max x y ≤ max (us i) (vs i) ∧ max (us i) (vs i) ≤ m + max x y
        rw [← max_add_add_left, ← max_add_add_left]
        exact ⟨max_le_max (hu i).1 (hv i).1, max_le_max (hu i).2 (hv i).2⟩
      infClosed' := by
        rintro ⟨x, us⟩ ⟨h₁, h₂, hu⟩ ⟨y, vs⟩ ⟨h₃, h₄, hv⟩
        refine ⟨le_min h₁ h₃, min_le_of_left_le h₂, fun i => ?_⟩
        change 1 + min x y ≤ min (us i) (vs i) ∧ min (us i) (vs i) ≤ m + min x y
        rw [← min_add_add_left, ← min_add_add_left]
        exact ⟨min_le_min (hu i).1 (hv i).1, min_le_min (hu i).2 (hv i).2⟩ }
  let e : box m n ≃ S :=
    { toFun := fun x => ⟨centers x, by
        obtain ⟨hx, hx', h⟩ := x.property
        exact ⟨by change -m ≤ -x.1.1; omega, by change -x.1.1 ≤ -1; omega,
          fun i => by
            have hi := h i
            change 1 + -x.1.1 ≤ x.1.2 i - x.1.1 ∧
              x.1.2 i - x.1.1 ≤ m + -x.1.1
            omega⟩⟩
      invFun := fun x => ⟨(-x.1.1, fun i => x.1.2 i - x.1.1), by
        obtain ⟨hx, hx', h⟩ := x.property
        refine ⟨?_, ?_, fun i => ?_⟩
        · change 1 ≤ -x.1.1
          omega
        · change -x.1.1 ≤ m
          omega
        · have hi := h i
          change 1 ≤ x.1.2 i - x.1.1 ∧ x.1.2 i - x.1.1 ≤ m
          omega⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Prod.ext
        · change - -x.1.1 = x.1.1
          simp
        · funext i
          change x.1.2 i - x.1.1 - -x.1.1 = x.1.2 i
          ring
      right_inv := fun x => by
        apply Subtype.ext
        apply Prod.ext
        · change - -x.1.1 = x.1.1
          simp
        · funext i
          change x.1.2 i - x.1.1 - -x.1.1 = x.1.2 i
          ring }
  refine ⟨S, rfl, e, fun _ => rfl, ?_, ?_⟩
  · intro x y
    change (-x.1.1 ≤ -y.1.1 ∧ _) ↔ _
    rw [neg_le_neg_iff]
    rfl
  · intro x y
    constructor <;> apply Prod.ext
    · change -min (-x.1.1) (-y.1.1) = _
      simp
    · funext i
      change min (x.1.2 i - x.1.1) (y.1.2 i - y.1.1) - min (-x.1.1) (-y.1.1) = _
      rw [min_neg_neg, sub_neg_eq_add]
    · change -max (-x.1.1) (-y.1.1) = _
      simp
    · funext i
      change max (x.1.2 i - x.1.1) (y.1.2 i - y.1.1) - max (-x.1.1) (-y.1.1) = _
      rw [max_neg_neg, sub_neg_eq_add]
