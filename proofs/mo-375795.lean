import OMAStatements.S_mo_375795

/-!
# Equivalence of triangle-coloring constraints and 2-CNF (`MO 375795`)

Proves `OMA.S_mo_375795.main` by showing pointwise for every coloring `b : V → Bool` that
`feasible M W b ↔ cnf M W b`: each triple condition on `blackCount b t` (`≥ 2` for `M` and `≤ 1`
for `W`) reduces to the three pairwise 2-SAT clauses by case analysis on the three Boolean values.
-/

namespace OMA.P_mo_375795

private lemma blackCount_ge_two_iff (x y z : Bool) :
    2 ≤ x.toNat + y.toNat + z.toNat ↔
      ((x || y) = true ∧ (x || z) = true ∧ (y || z) = true) := by
  cases x <;> cases y <;> cases z <;> decide

private lemma blackCount_le_one_iff (x y z : Bool) :
    x.toNat + y.toNat + z.toNat ≤ 1 ↔
      ((!x || !y) = true ∧ (!x || !z) = true ∧ (!y || !z) = true) := by
  cases x <;> cases y <;> cases z <;> decide

private lemma feasible_iff_cnf {V : Type} (M W : Set (OMA.S_mo_375795.Triple V))
    (b : V → Bool) :
    OMA.S_mo_375795.feasible M W b ↔ OMA.S_mo_375795.cnf M W b := by
  unfold OMA.S_mo_375795.feasible OMA.S_mo_375795.cnf OMA.S_mo_375795.blackCount
  constructor
  · rintro ⟨hM, hW⟩
    exact ⟨fun t ht => (blackCount_ge_two_iff _ _ _).mp (hM t ht),
           fun t ht => (blackCount_le_one_iff _ _ _).mp (hW t ht)⟩
  · rintro ⟨hM, hW⟩
    exact ⟨fun t ht => (blackCount_ge_two_iff _ _ _).mpr (hM t ht),
           fun t ht => (blackCount_le_one_iff _ _ _).mpr (hW t ht)⟩

private lemma main_aux : ∀ (V : Type) (M W : Set (OMA.S_mo_375795.Triple V)),
    (∃ b : V → Bool, OMA.S_mo_375795.feasible M W b) ↔
      ∃ b : V → Bool, OMA.S_mo_375795.cnf M W b := by
  intro V M W
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, (feasible_iff_cnf M W b).mp hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, (feasible_iff_cnf M W b).mpr hb⟩

end OMA.P_mo_375795

theorem OMA.solution : type_of% @OMA.S_mo_375795.main := OMA.P_mo_375795.main_aux
