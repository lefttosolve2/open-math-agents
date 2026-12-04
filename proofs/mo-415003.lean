import OMAStatements.S_mo_415003
import Mathlib

namespace OMA.X_mo_415003

open Finset Matrix OMA.S_mo_415003

lemma signed_ext {n : ℕ} {g h : Signed n} (hp : g.perm = h.perm) (hs : g.sign = h.sign) :
    g = h := by
  cases g
  cases h
  cases hp
  cases hs
  rfl

instance {n : ℕ} : Group (Signed n) where
  one := ⟨1, fun _ => 1⟩
  mul g h := ⟨g.perm * h.perm, fun i => g.sign i * h.sign (g.perm.symm i)⟩
  inv g := ⟨g.perm⁻¹, fun i => (g.sign (g.perm i))⁻¹⟩
  mul_assoc g h k := by
    apply signed_ext
    · exact mul_assoc g.perm h.perm k.perm
    · funext i
      exact mul_assoc (g.sign i) (h.sign (g.perm.symm i)) (k.sign (h.perm.symm (g.perm.symm i)))
  one_mul g := by
    apply signed_ext
    · exact one_mul g.perm
    · funext i
      exact one_mul (g.sign i)
  mul_one g := by
    apply signed_ext
    · exact mul_one g.perm
    · funext i
      exact mul_one (g.sign i)
  inv_mul_cancel g := by
    apply signed_ext
    · exact inv_mul_cancel g.perm
    · funext i
      exact inv_mul_cancel (g.sign (g.perm i))

lemma col_one {z : Bool} {n : ℕ} (v : Row z n) : col 1 v = v := by
  funext i
  exact one_smul ℤˣ (v i)

lemma col_mul {z : Bool} {n : ℕ} (g h : Signed n) (v : Row z n) :
    col (g * h) v = col g (col h v) := by
  funext i
  exact mul_smul (g.sign i) (h.sign (g.perm.symm i)) (v (h.perm.symm (g.perm.symm i)))

lemma direction_smul {z : Bool} {n : ℕ} (u : ℤˣ) (v : Row z n) :
    direction (z := z) (n := n) (fun i => u • v i) = direction v :=
  Quotient.sound ⟨u, rfl⟩

lemma colDirection_dir {z : Bool} {n : ℕ} (g : Signed n) (v : Row z n) :
    colDirection g (direction v) = direction (col g v) := rfl

lemma colDirection_one {z : Bool} {n : ℕ} (v : Direction z n) :
    colDirection 1 v = v := by
  induction v using Quotient.inductionOn with
  | _ v => exact congrArg direction (col_one v)

lemma colDirection_mul {z : Bool} {n : ℕ} (g h : Signed n) (v : Direction z n) :
    colDirection (g * h) v = colDirection g (colDirection h v) := by
  induction v using Quotient.inductionOn with
  | _ v => exact congrArg direction (col_mul g h v)

def rowChange {z : Bool} {n : ℕ} (g : Signed n) (A : Square z n) : Square z n :=
  Matrix.of fun i j => g.sign i • A (g.perm.symm i) j

def columnChange {z : Bool} {n : ℕ} (g : Signed n) (A : Square z n) : Square z n :=
  Matrix.of fun i => col g (A i)

lemma row_det_ne_iff {z : Bool} {n : ℕ} (g : Signed n) (A : Square z n) :
    (intMatrix (rowChange g A)).det ≠ 0 ↔ (intMatrix A).det ≠ 0 := by
  let M : Matrix (Fin n) (Fin n) ℤ := intMatrix A
  change (Matrix.of fun i j => (g.sign i : ℤ) * (M.submatrix g.perm.symm id) i j).det ≠ 0 ↔ M.det ≠ 0
  rw [det_mul_column (fun i => g.sign i : Fin n → ℤ) (M.submatrix g.perm.symm id),
    det_permute]
  simp [Finset.prod_ne_zero_iff, Units.ne_zero]

lemma column_det_ne_iff {z : Bool} {n : ℕ} (g : Signed n) (A : Square z n) :
    (intMatrix (columnChange g A)).det ≠ 0 ↔ (intMatrix A).det ≠ 0 := by
  let M : Matrix (Fin n) (Fin n) ℤ := intMatrix A
  change (Matrix.of fun i j => (g.sign j : ℤ) * (M.submatrix id g.perm.symm) i j).det ≠ 0 ↔ M.det ≠ 0
  rw [det_mul_row (fun i => g.sign i : Fin n → ℤ) (M.submatrix id g.perm.symm),
    det_permute']
  simp [Finset.prod_ne_zero_iff, Units.ne_zero]

lemma direction_injective {z : Bool} {n : ℕ} (A : Valid z n) :
    Function.Injective (fun i : Fin n => direction (A.val i)) := by
  intro i j he
  by_contra hij
  obtain ⟨u, hu⟩ := Quotient.exact he
  let M := intMatrix A.val
  have hrow : M i = (u : ℤ) • M j := by
    funext k
    exact congrArg (fun v : Row z n => (v k).val) hu.symm
  have hdet : M.det = 0 := by
    have hupdate : M.updateRow i ((u : ℤ) • M j) = M := by
      rw [← hrow, updateRow_eq_self]
    rw [← hupdate, det_updateRow_smul, det_updateRow_eq_zero (Ne.symm hij), mul_zero]
  exact A.2 hdet

open Classical in
noncomputable def rowSet {z : Bool} {n : ℕ} (A : Square z n) : Finset (Direction z n) :=
  univ.image fun i => direction (A i)

lemma rep_rowSet {z : Bool} {n : ℕ} (s : Finset (Direction z n)) (hs : s.card = n) :
    rowSet (representativeMatrix s hs) = s := by
  classical
  let e := (s.equivFinOfCardEq hs).symm
  have hr (i : Fin n) : direction (representativeMatrix s hs i) = (e i).val := Quotient.out_eq _
  ext d
  simp only [rowSet, mem_image, mem_univ, true_and, hr]
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).2
  · intro hd
    obtain ⟨i, hi⟩ := e.surjective ⟨d, hd⟩
    exact ⟨i, congrArg Subtype.val hi⟩

lemma rep_injective {z : Bool} {n : ℕ} (s : Finset (Direction z n)) (hs : s.card = n) :
    Function.Injective (fun i : Fin n => direction (representativeMatrix s hs i)) := by
  intro i j hij
  let e := (s.equivFinOfCardEq hs).symm
  have hr (k : Fin n) : direction (representativeMatrix s hs k) = (e k).val := Quotient.out_eq _
  exact e.injective (Subtype.ext ((hr i).symm.trans (hij.trans (hr j))))

lemma matching_rows {z : Bool} {n : ℕ} (A B : Square z n)
    (hB : Function.Injective (fun i : Fin n => direction (B i)))
    (hs : rowSet A = rowSet B) :
    ∃ g : Signed n, rowChange g A = B := by
  classical
  have hmatch (i : Fin n) : ∃ j : Fin n, direction (A j) = direction (B i) := by
    have hm : direction (B i) ∈ rowSet B := mem_image.mpr ⟨i, mem_univ _, rfl⟩
    rw [← hs] at hm
    obtain ⟨j, _, hj⟩ := mem_image.mp hm
    exact ⟨j, hj⟩
  choose f hf using hmatch
  have hfi : Function.Injective f := fun i j h => hB ((hf i).symm.trans
    ((congrArg (fun k => direction (A k)) h).trans (hf j)))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  have hsign (i : Fin n) : ∃ u : ℤˣ, ∀ j : Fin n, u • A (e i) j = B i j := by
    obtain ⟨u, hu⟩ := Quotient.exact (hf i).symm
    exact ⟨u, fun j => congrFun hu j⟩
  choose u hu using hsign
  refine ⟨⟨e.symm, u⟩, ?_⟩
  ext i j
  exact congrArg (fun a : Entry z => a.val) (hu i j)

lemma rowSet_basis {z : Bool} {n : ℕ} (A : Valid z n) : basisTest (rowSet A.val) := by
  classical
  have hc : (rowSet A.val).card = n := by
    unfold rowSet
    rw [card_image_of_injective _ (direction_injective A), card_univ, Fintype.card_fin]
  refine ⟨hc, ?_⟩
  obtain ⟨g, hg⟩ := matching_rows A.val (representativeMatrix (rowSet A.val) hc)
    (rep_injective _ _) (rep_rowSet _ _).symm
  rw [← hg, row_det_ne_iff]
  exact A.2

lemma rowSet_rowChange {z : Bool} {n : ℕ} (g : Signed n) (A : Square z n) :
    rowSet (rowChange g A) = rowSet A := by
  classical
  have hr (i : Fin n) : direction (rowChange g A i) = direction (A (g.perm.symm i)) :=
    direction_smul (g.sign i) (A (g.perm.symm i))
  ext d
  simp only [rowSet, mem_image, mem_univ, true_and, hr]
  exact ⟨fun ⟨i, hi⟩ => ⟨g.perm.symm i, hi⟩,
    fun ⟨i, hi⟩ => ⟨g.perm i, by simpa using hi⟩⟩

open Classical in
lemma rowSet_columnChange {z : Bool} {n : ℕ} (g : Signed n) (A : Square z n) :
    rowSet (columnChange g A) = (rowSet A).image (colDirection g) := by
  simp only [rowSet, image_image, Function.comp_def, colDirection_dir]
  rfl

abbrev Basis (z : Bool) (n : ℕ) := {s : Finset (Direction z n) // basisTest s}

noncomputable def toBasis {z : Bool} {n : ℕ} (A : Valid z n) : Basis z n :=
  ⟨rowSet A.val, rowSet_basis A⟩

noncomputable def fromBasis {z : Bool} {n : ℕ} (s : Basis z n) : Valid z n :=
  ⟨representativeMatrix s.val s.2.choose, s.2.choose_spec⟩

lemma to_from {z : Bool} {n : ℕ} (s : Basis z n) : toBasis (fromBasis s) = s :=
  Subtype.ext (rep_rowSet _ _)

open Classical in
lemma column_basis {z : Bool} {n : ℕ} (g : Signed n) (s : Basis z n) :
    basisTest (s.val.image (colDirection g)) := by
  let A := fromBasis s
  have hA : rowSet A.val = s.val := rep_rowSet _ _
  let B : Valid z n := ⟨columnChange g A.val, (column_det_ne_iff g A.val).mpr A.2⟩
  have hB := rowSet_basis B
  change basisTest (rowSet (columnChange g A.val)) at hB
  rwa [rowSet_columnChange, hA] at hB

open Classical in
noncomputable instance {z : Bool} {n : ℕ} : MulAction (Signed n) (Basis z n) where
  smul g s := ⟨s.val.image (colDirection g), column_basis g s⟩
  one_smul s := Subtype.ext (by
    change s.val.image (colDirection 1) = s.val
    rw [show colDirection (z := z) (1 : Signed n) = id from funext colDirection_one,
      image_id])
  mul_smul g h s := Subtype.ext (by
    change s.val.image (colDirection (g * h)) =
      (s.val.image (colDirection h)).image (colDirection g)
    rw [image_image]
    exact image_congr (fun v _ => colDirection_mul g h v))

lemma transform_toBasis {z : Bool} {n : ℕ} (A B : Valid z n) (g h : Signed n)
    (ht : transform g h A.val = B.val) :
    h • toBasis A = toBasis B := by
  classical
  apply Subtype.ext
  change (rowSet A.val).image (colDirection h) = rowSet B.val
  rw [← rowSet_columnChange, ← ht]
  change rowSet (columnChange h A.val) = rowSet (rowChange g (columnChange h A.val))
  rw [rowSet_rowChange]

lemma toBasis_transform {z : Bool} {n : ℕ} (A B : Valid z n) (h : Signed n)
    (ht : h • toBasis A = toBasis B) :
    ∃ g : Signed n, transform g h A.val = B.val := by
  classical
  have hs := congrArg Subtype.val ht
  change (rowSet A.val).image (colDirection h) = rowSet B.val at hs
  rw [← rowSet_columnChange] at hs
  obtain ⟨g, hg⟩ := matching_rows _ _ (direction_injective B) hs
  exact ⟨g, hg⟩

abbrev Orbits (z : Bool) (n : ℕ) := MulAction.orbitRel.Quotient (Signed n) (Basis z n)

noncomputable def orbitMap {z : Bool} {n : ℕ} : Classes z n → Orbits z n :=
  Quot.lift (fun A => ⟦toBasis A⟧) (by
    rintro A B ⟨g, h, hAB⟩
    apply Quotient.sound
    change ∃ k : Signed n, k • toBasis B = toBasis A
    exact ⟨h⁻¹, by rw [← transform_toBasis A B g h hAB, inv_smul_smul]⟩)

lemma orbitMap_injective {z : Bool} {n : ℕ} :
    Function.Injective (orbitMap : Classes z n → Orbits z n) := by
  intro a b
  refine Quot.inductionOn a ?_
  intro A
  refine Quot.inductionOn b ?_
  intro B h
  change (⟦toBasis A⟧ : Orbits z n) = ⟦toBasis B⟧ at h
  have he := Quotient.exact h.symm
  change ∃ k : Signed n, k • toBasis A = toBasis B at he
  obtain ⟨k, hk⟩ := he
  obtain ⟨j, hj⟩ := toBasis_transform A B k hk
  exact Quot.sound ⟨j, k, hj⟩

lemma orbitMap_surjective {z : Bool} {n : ℕ} :
    Function.Surjective (orbitMap : Classes z n → Orbits z n) := by
  intro b
  refine Quotient.inductionOn b ?_
  intro s
  refine ⟨Quot.mk _ (fromBasis s), ?_⟩
  change (⟦toBasis (fromBasis s)⟧ : Orbits z n) = ⟦s⟧
  rw [to_from]

open Classical in
noncomputable def fixedEquiv (z : Bool) {n : ℕ} (g : Signed n) :
    ↥(MulAction.fixedBy (Basis z n) g) ≃
      {s : Finset (Direction z n) // basisTest s ∧ s.image (colDirection g) = s} where
  toFun s := ⟨s.val.val, s.val.2, congrArg Subtype.val s.2⟩
  invFun s := ⟨⟨s.val, s.2.1⟩, Subtype.ext s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma signed_card (n : ℕ) : Fintype.card (Signed n) = 2 ^ n * n.factorial := by
  classical
  rw [Fintype.card_congr (signedEquiv n), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_units_int, mul_comm]

end OMA.X_mo_415003

open OMA.X_mo_415003 OMA.S_mo_415003

theorem OMA.solution : type_of% @OMA.S_mo_415003.main := by
  intro n z
  classical
  let _ : Fintype (Basis z n) := Fintype.ofFinite _
  let _ : Fintype (Orbits z n) := Fintype.ofFinite _
  let _ : ∀ g : Signed n, Fintype ↥(MulAction.fixedBy (Basis z n) g) := fun _ => Fintype.ofFinite _
  have hcanon (g : Signed n) : Fintype.card ↥(MulAction.fixedBy (Basis z n) g) =
      fixedBasisCount z g :=
    Nat.card_eq_fintype_card.symm.trans (Nat.card_congr (fixedEquiv z g))
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Signed n) (Basis z n)
  simp only [hcanon] at hb
  rw [← signed_card, hb, Nat.mul_div_cancel _ Fintype.card_pos]
  exact (Nat.card_congr (Equiv.ofBijective orbitMap ⟨orbitMap_injective, orbitMap_surjective⟩)).trans
    Nat.card_eq_fintype_card
