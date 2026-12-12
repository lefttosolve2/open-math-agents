import OMAStatements.S_mo_502047

namespace OMA.R_mo_502047_R1

open OMA.S_mo_502047
open scoped BigOperators

local instance {P : Type} [Fintype P] [DecidableEq P] : LieRing (Matrix P P ℂ) :=
  LieRing.ofAssociativeRing

local instance {P : Type} [Fintype P] [DecidableEq P] : LieAlgebra ℂ (Matrix P P ℂ) :=
  LieAlgebra.ofAssociativeAlgebra

private abbrev Replicas {P : Type} (m : P → ℕ) := Σ p : P, Fin (m p)

/-- Replace each vertex by an antichain, with all comparisons between distinct fibers inherited
from the base poset. -/
private abbrev replicaOrder {P : Type} [PartialOrder P] (m : P → ℕ) : PartialOrder (Replicas m) where
  le a b := a = b ∨ a.1 < b.1
  lt a b := a.1 < b.1
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    exact Or.inr (lt_trans hab hbc)
  lt_iff_le_not_ge a b := by
    constructor
    · intro hab
      refine ⟨Or.inr hab, ?_⟩
      rintro (rfl | hba)
      · exact (lt_irrefl _ hab)
      · exact (lt_asymm hab hba)
    · rintro ⟨rfl | hab, hba⟩
      · exact (hba (Or.inl rfl)).elim
      · exact hab
  le_antisymm a b hab hba := by
    rcases hab with h | hab
    · exact h
    rcases hba with h | hba
    · exact h.symm
    · exact (lt_asymm hab hba).elim

private theorem replica_cover {P : Type} [PartialOrder P] (m : P → ℕ)
    (hm : ∀ p, 0 < m p) (a b : Replicas m) :
    @CovBy (Replicas m) (replicaOrder m).toLT a b ↔ a.1 ⋖ b.1 := by
  change (a.1 < b.1 ∧ ∀ c : Replicas m, a.1 < c.1 → ¬ c.1 < b.1) ↔ a.1 ⋖ b.1
  constructor
  · rintro ⟨hab, h⟩
    exact ⟨hab, fun {p} => h ⟨p, ⟨0, hm p⟩⟩⟩
  · rintro ⟨hab, h⟩
    exact ⟨hab, fun c => h (c := c.1)⟩

private theorem complex_size_ne_zero {P : Type} (m : P → ℕ) (hm : ∀ p, 0 < m p) (p : P) :
    (m p : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hm p))

/-- Matrices on the base act on fiber-constant vectors and kill fiberwise zero-sum vectors.
Divide by the column multiplicity so summation over each intermediate fiber cancels it. -/
private noncomputable def inflate {P : Type} (m : P → ℕ) (A : Matrix P P ℂ) :
    Matrix (Replicas m) (Replicas m) ℂ :=
  Matrix.of fun a b => A a.1 b.1 / (m b.1 : ℂ)

private theorem inflate_mul {P : Type} [Fintype P] (m : P → ℕ) (hm : ∀ p, 0 < m p)
    (A B : Matrix P P ℂ) : inflate m (A * B) = inflate m A * inflate m B := by
  ext a b
  simp only [inflate, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [complex_size_ne_zero m hm]

private noncomputable def inflateLie {P : Type} [Fintype P] [DecidableEq P]
    (m : P → ℕ) (hm : ∀ p, 0 < m p) :
    Matrix P P ℂ →ₗ⁅ℂ⁆ Matrix (Replicas m) (Replicas m) ℂ where
  toFun := inflate m
  map_add' A B := by ext a b; simp [inflate, add_div]
  map_smul' c A := by ext a b; simp [inflate, mul_div_assoc]
  map_lie' {A B} := by
    rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket]
    change inflate m (A * B - B * A) = inflate m A * inflate m B - inflate m B * inflate m A
    have hsub (X Y : Matrix P P ℂ) : inflate m (X - Y) = inflate m X - inflate m Y := by
      ext a b
      simp [inflate, sub_div]
    rw [hsub, inflate_mul m hm, inflate_mul m hm]

private theorem inflate_injective {P : Type} [Fintype P] [DecidableEq P]
    (m : P → ℕ) (hm : ∀ p, 0 < m p) : Function.Injective (inflateLie m hm) := by
  intro A B hab
  ext p q
  have h := congrFun (congrFun hab ⟨p, ⟨0, hm p⟩⟩) ⟨q, ⟨0, hm q⟩⟩
  change A p q / (m q : ℂ) = B p q / (m q : ℂ) at h
  exact (div_left_inj' (complex_size_ne_zero m hm q)).mp h

private noncomputable def weightedUp {P : Type} [Fintype P] [DecidableEq P] [PartialOrder P]
    (m : P → ℕ) : Matrix P P ℂ :=
  Matrix.of fun p q => upOp P p q * (m q : ℂ)

private noncomputable def weightedDown {P : Type} [Fintype P] [DecidableEq P] [PartialOrder P]
    (m : P → ℕ) : Matrix P P ℂ :=
  Matrix.of fun p q => downOp P p q * (m q : ℂ)

private noncomputable def weightedSpan {P : Type} [Fintype P] [DecidableEq P] [PartialOrder P]
    (m : P → ℕ) : LieSubalgebra ℂ (Matrix P P ℂ) :=
  LieSubalgebra.lieSpan ℂ (Matrix P P ℂ) {weightedUp m, weightedDown m}

private theorem weighted_realization {P : Type} [Fintype P] [DecidableEq P] [PartialOrder P]
    (m : P → ℕ) (hm : ∀ p, 0 < m p) :
    letI := replicaOrder m
    Nonempty (weightedSpan m ≃ₗ⁅ℂ⁆ posetLieAlgebra (Replicas m)) := by
  let _ := replicaOrder m
  let f := inflateLie m hm
  have hup : f (weightedUp m) = upOp (Replicas m) := by
    ext a b
    change upOp P a.1 b.1 * (m b.1 : ℂ) / (m b.1 : ℂ) = upOp (Replicas m) a b
    rw [mul_div_cancel_right₀ _ (complex_size_ne_zero m hm b.1)]
    simp only [upOp, Matrix.of_apply]
    by_cases h : b.1 ⋖ a.1
    · rw [if_pos h, if_pos ((replica_cover m hm b a).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((replica_cover m hm b a).mp h'))]
  have hdown : f (weightedDown m) = downOp (Replicas m) := by
    ext a b
    change downOp P a.1 b.1 * (m b.1 : ℂ) / (m b.1 : ℂ) = downOp (Replicas m) a b
    rw [mul_div_cancel_right₀ _ (complex_size_ne_zero m hm b.1)]
    simp only [downOp, Matrix.transpose_apply, upOp, Matrix.of_apply]
    by_cases h : a.1 ⋖ b.1
    · rw [if_pos h, if_pos ((replica_cover m hm a b).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((replica_cover m hm a b).mp h'))]
  have himage : (weightedSpan m).map f = posetLieAlgebra (Replicas m) := by
    rw [weightedSpan, LieSubalgebra.map_lieSpan, Set.image_insert_eq, Set.image_singleton, hup, hdown]
    rfl
  let e := (weightedSpan m).equivMapOfInjective f (inflate_injective m hm)
  exact ⟨himage ▸ e⟩

private def HasWeightedModel (L : Type) [LieRing L] [LieAlgebra ℂ L] : Prop :=
  ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (_ : PartialOrder P)
    (m : P → ℕ), (∀ p, 0 < m p) ∧ Nonempty (L ≃ₗ⁅ℂ⁆ weightedSpan m)

/-- Complex dimensions of the four exceptional types unresolved in the source. -/
private def specialDimensions : Finset ℕ := {52, 78, 133, 248}

/-- Weighted models in the dimensions outside the four unresolved exceptional cases. -/
def H1 : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L],
    Module.finrank ℂ L ∉ specialDimensions → HasWeightedModel L

/-- Weighted models in dimensions 52, 78, 133 and 248. The test is on dimension so this also
includes other simple Lie algebras with those dimensions. -/
def H2 : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L],
    Module.finrank ℂ L ∈ specialDimensions → HasWeightedModel L

theorem main : H1 → H2 → type_of% @OMA.S_mo_502047.main := by
  intro hgeneral hspecial L _ _ _ _
  have hmodel : HasWeightedModel L := by
    by_cases h : Module.finrank ℂ L ∈ specialDimensions
    · exact hspecial L h
    · exact hgeneral L h
  obtain ⟨P, _, _, _, m, hm, ⟨e⟩⟩ := hmodel
  let _ := replicaOrder m
  obtain ⟨e'⟩ := weighted_realization m hm
  exact ⟨Replicas m, inferInstance, inferInstance, inferInstance, ⟨e.trans e'⟩⟩

end OMA.R_mo_502047_R1
