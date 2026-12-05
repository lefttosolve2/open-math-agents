import OMAStatements.S_mo_415003
import Mathlib

namespace OMA.P415003

open OMA.S_mo_415003

section helpers

variable {z : Bool} {n : ℕ}

instance (priority := 10000) entryAction : MulAction ℤˣ (Entry z) :=
  inferInstanceAs (MulAction ℤˣ (Entry z))

instance (priority := 10000) entrySMul : SMul ℤˣ (Entry z) := entryAction.toSMul

instance (priority := 10000) rowAction : MulAction ℤˣ (Row z n) := Pi.mulAction ℤˣ

instance (priority := 10000) rowSMul : SMul ℤˣ (Row z n) := rowAction.toSMul

instance signedOne : One (Signed n) := ⟨⟨1, fun _ => 1⟩⟩

instance signedMul : Mul (Signed n) :=
  ⟨fun g h => ⟨g.perm * h.perm, fun i => g.sign i * h.sign (g.perm.symm i)⟩⟩

instance signedInv : Inv (Signed n) :=
  ⟨fun g => ⟨g.perm⁻¹, fun i => (g.sign (g.perm i))⁻¹⟩⟩

theorem signed_ext {g h : Signed n} (h1 : g.perm = h.perm) (h2 : g.sign = h.sign) : g = h := by
  cases g; cases h; simp_all

instance signedGroup : Group (Signed n) :=
  Group.ofLeftAxioms
    (by
      intro a b c
      apply signed_ext
      · exact mul_assoc _ _ _
      · funext i
        show a.sign i * b.sign (a.perm.symm i) * c.sign (b.perm.symm (a.perm.symm i))
          = a.sign i * (b.sign (a.perm.symm i) * c.sign (b.perm.symm (a.perm.symm i)))
        rw [mul_assoc])
    (by
      intro a
      apply signed_ext
      · exact one_mul _
      · funext i
        show (1 : ℤˣ) * a.sign i = a.sign i
        rw [one_mul])
    (by
      intro a
      apply signed_ext
      · exact inv_mul_cancel _
      · funext i
        show (a.sign (a.perm i))⁻¹ * a.sign (a.perm i) = 1
        rw [inv_mul_cancel])

theorem col_one (v : Row z n) : col (1 : Signed n) v = v := by
  funext i
  show (1 : ℤˣ) • v i = v i
  exact one_smul _ _

theorem col_mul (g h : Signed n) (v : Row z n) : col (g * h) v = col g (col h v) := by
  funext i
  show (g.sign i * h.sign (g.perm.symm i)) • v (h.perm.symm (g.perm.symm i))
    = g.sign i • (h.sign (g.perm.symm i) • v (h.perm.symm (g.perm.symm i)))
  rw [mul_smul]

theorem direction_smul (u : ℤˣ) (v : Row z n) : direction (u • v) = direction v :=
  Quotient.sound ⟨u, rfl⟩

theorem direction_eq_iff (v w : Row z n) : direction v = direction w ↔ ∃ u : ℤˣ, u • w = v := by
  constructor
  · intro h
    exact Quotient.exact h
  · rintro ⟨u, rfl⟩
    exact direction_smul u w

theorem colDirection_one (q : Direction z n) : colDirection (1 : Signed n) q = q := by
  induction q using Quotient.inductionOn with
  | _ v =>
    show direction (col 1 v) = direction v
    rw [col_one]

theorem colDirection_mul (g h : Signed n) (q : Direction z n) :
    colDirection (g * h) q = colDirection g (colDirection h q) := by
  induction q using Quotient.inductionOn with
  | _ v =>
    show direction (col (g * h) v) = direction (col g (col h v))
    rw [col_mul]

theorem intMatrix_transform (r c : Signed n) (A : Square z n) :
    intMatrix (transform r c A) = Matrix.of (fun i j => (r.sign i : ℤ) *
      (Matrix.of (fun i j => (c.sign j : ℤ) *
        ((intMatrix A).submatrix r.perm.symm c.perm.symm) i j)) i j) := by
  ext i j
  rfl

theorem det_transform_ne (r c : Signed n) (A : Square z n) (hA : (intMatrix A).det ≠ 0) :
    (intMatrix (transform r c A)).det ≠ 0 := by
  rw [intMatrix_transform, Matrix.det_mul_column, Matrix.det_mul_row]
  have h1 : ((intMatrix A).submatrix r.perm.symm c.perm.symm).det ≠ 0 := by
    rw [← abs_ne_zero, Matrix.abs_det_submatrix_equiv_equiv]
    exact abs_ne_zero.mpr hA
  have h2 : ∀ s : Fin n → ℤˣ, (∏ i, (s i : ℤ)) ≠ 0 :=
    fun s => Finset.prod_ne_zero_iff.mpr (fun i _ => Units.ne_zero _)
  exact mul_ne_zero (h2 _) (mul_ne_zero (h2 _) h1)

theorem direction_injective (A : Square z n) (hA : (intMatrix A).det ≠ 0) :
    Function.Injective (fun i => direction (A i)) := by
  intro i j hij
  by_contra hne
  obtain ⟨u, hu⟩ := (direction_eq_iff _ _).mp hij
  apply hA
  have key : intMatrix A = (intMatrix A).updateRow i ((u : ℤ) • (intMatrix A) j) := by
    ext a b
    by_cases ha : a = i
    · subst ha
      rw [Matrix.updateRow_self]
      show (A a b).val = (u : ℤ) * (A j b).val
      rw [← hu]
      rfl
    · rw [Matrix.updateRow_ne ha]
  rw [key, Matrix.det_updateRow_smul, Matrix.det_updateRow_eq_zero (fun h => hne h.symm), mul_zero]

theorem exists_row_transform (A M : Square z n) (c : Signed n)
    (hinj : Function.Injective (fun i => direction (M i)))
    (hsub : ∀ i, ∃ j, direction (M i) = direction (col c (A j))) :
    ∃ r : Signed n, transform r c A = M := by
  choose σ hσ using hsub
  have hu : ∀ i, ∃ u : ℤˣ, u • col c (A (σ i)) = M i :=
    fun i => (direction_eq_iff _ _).mp (hσ i)
  choose u hu using hu
  have hσi : Function.Injective σ := by
    intro i j hij
    apply hinj
    show direction (M i) = direction (M j)
    rw [hσ i, hσ j, hij]
  have hσb : Function.Bijective σ := hσi.bijective_of_finite
  refine ⟨⟨(Equiv.ofBijective σ hσb).symm, u⟩, ?_⟩
  funext i
  exact hu i

theorem rep_direction (s : Finset (Direction z n)) (h : s.card = n) (i : Fin n) :
    direction (representativeMatrix s h i) = ((s.equivFinOfCardEq h).symm i).val :=
  Quotient.out_eq _

theorem rep_injective (s : Finset (Direction z n)) (h : s.card = n) :
    Function.Injective (fun i => direction (representativeMatrix s h i)) := by
  have : (fun i => direction (representativeMatrix s h i))
      = fun i => ((s.equivFinOfCardEq h).symm i).val := by
    funext i
    exact rep_direction s h i
  rw [this]
  exact Subtype.val_injective.comp (Equiv.injective _)

theorem rep_mem (s : Finset (Direction z n)) (h : s.card = n) (i : Fin n) :
    direction (representativeMatrix s h i) ∈ s := by
  rw [rep_direction]
  exact ((s.equivFinOfCardEq h).symm i).2

open Classical in
noncomputable def rowSet (A : Square z n) : Finset (Direction z n) :=
  Finset.univ.image (fun i => direction (A i))

open Classical in
theorem mem_rowSet (A : Square z n) (q : Direction z n) :
    q ∈ rowSet A ↔ ∃ i, direction (A i) = q := by
  simp [rowSet]

open Classical in
theorem rowSet_rep (s : Finset (Direction z n)) (h : s.card = n) :
    rowSet (representativeMatrix s h) = s := by
  ext q
  rw [mem_rowSet]
  constructor
  · rintro ⟨i, rfl⟩
    exact rep_mem s h i
  · intro hq
    refine ⟨s.equivFinOfCardEq h ⟨q, hq⟩, ?_⟩
    rw [rep_direction, Equiv.symm_apply_apply]

open Classical in
theorem rowSet_transform (r c : Signed n) (A : Square z n) :
    rowSet (transform r c A) = (rowSet A).image (colDirection c) := by
  ext q
  rw [mem_rowSet, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨direction (A (r.perm.symm i)), (mem_rowSet _ _).mpr ⟨_, rfl⟩, ?_⟩
    show direction (col c (A (r.perm.symm i)))
      = direction (r.sign i • col c (A (r.perm.symm i)))
    rw [direction_smul]
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, rfl⟩ := (mem_rowSet _ _).mp hp
    refine ⟨r.perm j, ?_⟩
    show direction (r.sign (r.perm j) • col c (A (r.perm.symm (r.perm j))))
      = direction (col c (A j))
    rw [direction_smul, Equiv.symm_apply_apply]

open Classical in
theorem basisTest_iff (s : Finset (Direction z n)) :
    basisTest s ↔ ∃ A : Square z n, (intMatrix A).det ≠ 0 ∧ rowSet A = s := by
  constructor
  · rintro ⟨h, hd⟩
    exact ⟨representativeMatrix s h, hd, rowSet_rep s h⟩
  · rintro ⟨A, hA, rfl⟩
    have hcard : (rowSet A).card = n := by
      rw [rowSet, Finset.card_image_of_injective _ (direction_injective A hA), Finset.card_univ,
        Fintype.card_fin]
    refine ⟨hcard, ?_⟩
    obtain ⟨r, hr⟩ := exists_row_transform A (representativeMatrix (rowSet A) hcard) 1
      (rep_injective _ hcard) (by
        intro i
        obtain ⟨j, hj⟩ := (mem_rowSet _ _).mp (rep_mem (rowSet A) hcard i)
        exact ⟨j, by rw [col_one]; exact hj.symm⟩)
    rw [← hr]
    exact det_transform_ne r 1 A hA

open Classical in
theorem basisTest_image (g : Signed n) (s : Finset (Direction z n)) (hs : basisTest s) :
    basisTest (s.image (colDirection g)) := by
  obtain ⟨A, hA, rfl⟩ := (basisTest_iff s).mp hs
  exact (basisTest_iff _).mpr ⟨transform 1 g A, det_transform_ne 1 g A hA, rowSet_transform 1 g A⟩

abbrev BasisSet (z : Bool) (n : ℕ) := {s : Finset (Direction z n) // basisTest s}

open Classical in
noncomputable instance basisAction : MulAction (Signed n) (BasisSet z n) where
  smul g s := ⟨s.val.image (colDirection g), basisTest_image g s.val s.prop⟩
  one_smul s := by
    apply Subtype.ext
    show s.val.image (colDirection 1) = s.val
    have : (colDirection (1 : Signed n) : Direction z n → Direction z n) = id :=
      funext colDirection_one
    rw [this, Finset.image_id]
  mul_smul g h s := by
    apply Subtype.ext
    show s.val.image (colDirection (g * h)) = (s.val.image (colDirection h)).image (colDirection g)
    rw [Finset.image_image]
    congr 1
    funext q
    exact colDirection_mul g h q

open Classical in
theorem smul_val (g : Signed n) (s : BasisSet z n) :
    (g • s).val = s.val.image (colDirection g) := rfl

noncomputable def rowClass (A : Valid z n) : BasisSet z n :=
  ⟨rowSet A.val, (basisTest_iff _).mpr ⟨A.val, A.prop, rfl⟩⟩

theorem rowClass_rel (A B : Valid z n) (h : ∃ r c : Signed n, transform r c A.val = B.val) :
    (MulAction.orbitRel (Signed n) (BasisSet z n)).r (rowClass A) (rowClass B) := by
  obtain ⟨r, c, h⟩ := h
  apply (MulAction.orbitRel (Signed n) (BasisSet z n)).symm
  refine ⟨c, ?_⟩
  apply Subtype.ext
  show (c • rowClass A).val = rowSet B.val
  rw [smul_val, ← h, rowSet_transform]
  rfl

noncomputable def classMap :
    Classes z n → Quotient (MulAction.orbitRel (Signed n) (BasisSet z n)) :=
  Quot.map rowClass rowClass_rel

open Classical in
theorem classMap_bijective : Function.Bijective (classMap (z := z) (n := n)) := by
  constructor
  · intro a b
    induction a using Quot.ind with
    | _ A =>
    induction b using Quot.ind with
    | _ B =>
    intro h
    have h' : (MulAction.orbitRel (Signed n) (BasisSet z n)).r (rowClass A) (rowClass B) :=
      Quotient.exact h
    obtain ⟨c, hc⟩ := h'
    have hc' : (c • rowClass B).val = rowSet A.val := congrArg Subtype.val hc
    rw [smul_val] at hc'
    obtain ⟨r, hr⟩ := exists_row_transform B.val A.val c (direction_injective A.val A.prop) (by
      intro i
      have hi : direction (A.val i) ∈ rowSet A.val := (mem_rowSet _ _).mpr ⟨i, rfl⟩
      rw [← hc'] at hi
      obtain ⟨q, hq, hq2⟩ := Finset.mem_image.mp hi
      obtain ⟨j, rfl⟩ := (mem_rowSet _ _).mp hq
      exact ⟨j, hq2.symm⟩)
    exact (Quot.sound ⟨r, c, hr⟩).symm
  · intro q
    induction q using Quot.ind with
    | _ x =>
    obtain ⟨A, hA, hs⟩ := (basisTest_iff x.val).mp x.prop
    exact ⟨Quot.mk _ ⟨A, hA⟩, congrArg (Quot.mk _) (Subtype.ext hs)⟩

theorem card_signed : Fintype.card (Signed n) = 2 ^ n * n.factorial := by
  rw [Fintype.card_congr (signedEquiv n), Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin, mul_comm]

end helpers

end OMA.P415003

open OMA.S_mo_415003 OMA.P415003 in
theorem OMA.solution : type_of% @OMA.S_mo_415003.main := by
  intro n z
  classical
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Signed n) (BasisSet z n)
  have h1 : Nat.card (Classes z n)
      = Fintype.card (Quotient (MulAction.orbitRel (Signed n) (BasisSet z n))) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.ofBijective _ classMap_bijective)
  have h2 : ∀ g : Signed n,
      fixedBasisCount z g = Fintype.card (MulAction.fixedBy (BasisSet z n) g) := by
    intro g
    rw [← Nat.card_eq_fintype_card]
    unfold fixedBasisCount
    exact Nat.card_congr ⟨fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext y.2.2⟩,
      fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Finset.sum_congr rfl (fun g _ => h2 g), hB, h1, card_signed]
  exact (Nat.mul_div_cancel _ (by positivity)).symm
