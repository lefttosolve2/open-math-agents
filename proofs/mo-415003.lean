import OMAStatements.S_mo_415003
import Mathlib

/-!
Proof of the statement for MathOverflow question 415003
(https://mathoverflow.net/questions/415003): the number of nonsingular `n × n` matrices with
entries in `{-1,1}` (or `{-1,0,1}`), up to signed row and column permutations, equals the
Burnside average over signed column permutations of the number of fixed "basis sets" of row
directions.

Outline.
* `Signed n` is given its hyperoctahedral group structure, chosen so that
  `col (g * h) = col g ∘ col h`; it has `2^n * n!` elements.
* A nonsingular matrix has pairwise non-proportional rows, so its set of row directions
  (`rowDirs`) has `n` elements and passes `basisTest`; conversely the representative matrix of a
  passing set has that set as its row directions. Determinants are compared through
  `N = P * M` factorisations, so only `det_mul` is needed.
* Signed column permutations act on passing sets; two nonsingular matrices are related by
  `transform` exactly when their row-direction sets lie in one orbit. Hence classes are in
  bijection with orbits, and Burnside's lemma
  (`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`) finishes.

AI-assisted (Claude). Credit @timlantin.
-/

namespace OMA.P415003
open OMA.S_mo_415003
open Classical

variable {z : Bool} {n : ℕ}

/-- Shortcut instances (the same Pi instances the statement elaborates to), to keep instance
search on rows fast when all of Mathlib is imported. -/
instance rowMulAction : MulAction ℤˣ (Row z n) := Pi.mulAction ℤˣ
instance rowSMul : SMul ℤˣ (Row z n) := rowMulAction.toSMul
instance rowMulAction' : MulAction ℤˣ (Fin n → Entry z) := Pi.mulAction ℤˣ
instance rowSMul' : SMul ℤˣ (Fin n → Entry z) := rowMulAction.toSMul

theorem signed_ext {g h : Signed n} (hp : g.perm = h.perm) (hs : g.sign = h.sign) : g = h := by
  cases g; cases h; cases hp; cases hs; rfl

instance : Mul (Signed n) :=
  ⟨fun g h => ⟨g.perm * h.perm, fun i => g.sign i * h.sign (g.perm.symm i)⟩⟩
instance : One (Signed n) := ⟨⟨1, fun _ => 1⟩⟩
instance : Inv (Signed n) := ⟨fun g => ⟨g.perm⁻¹, fun i => (g.sign (g.perm i))⁻¹⟩⟩

instance : Group (Signed n) := Group.ofLeftAxioms
  (by
    intro a b c
    apply signed_ext
    · exact mul_assoc _ _ _
    · funext i
      show a.sign i * b.sign (a.perm.symm i) * c.sign ((a.perm * b.perm).symm i)
        = a.sign i * (b.sign (a.perm.symm i) * c.sign (b.perm.symm (a.perm.symm i)))
      rw [mul_assoc]; rfl)
  (by
    intro a
    apply signed_ext
    · exact one_mul _
    · funext i
      show 1 * a.sign ((1 : Equiv.Perm (Fin n)).symm i) = a.sign i
      rw [one_mul]; rfl)
  (by
    intro a
    apply signed_ext
    · exact inv_mul_cancel _
    · funext i
      show (a.sign (a.perm i))⁻¹ * a.sign ((a.perm⁻¹).symm i) = 1
      exact inv_mul_cancel _)

theorem col_mul (g h : Signed n) (v : Row z n) : col (g * h) v = col g (col h v) := by
  funext i
  show (g.sign i * h.sign (g.perm.symm i)) • v ((g.perm * h.perm).symm i)
    = g.sign i • (h.sign (g.perm.symm i) • v (h.perm.symm (g.perm.symm i)))
  rw [mul_smul]; rfl

theorem col_one (v : Row z n) : col (1 : Signed n) v = v := by
  funext i
  show (1 : ℤˣ) • v ((1 : Equiv.Perm (Fin n)).symm i) = v i
  rw [one_smul]; rfl

theorem dir_smul (u : ℤˣ) (v : Row z n) : direction (u • v) = direction v :=
  Quotient.sound ⟨u, rfl⟩

theorem dir_exact {v w : Row z n} (h : direction v = direction w) : ∃ u : ℤˣ, u • w = v :=
  Quotient.exact h

theorem colDir_one (d : Direction z n) : colDirection (1 : Signed n) d = d :=
  Quotient.inductionOn d fun v => congrArg direction (col_one v)

theorem colDir_mul (g h : Signed n) (d : Direction z n) :
    colDirection (g * h) d = colDirection g (colDirection h d) :=
  Quotient.inductionOn d fun v => congrArg direction (col_mul g h v)

/-! ### Determinant comparisons -/

theorem det_ne_of_rows (A B : Square z n) (h : ∀ i, ∃ k, ∃ u : ℤˣ, A i = u • B k)
    (hA : (intMatrix A).det ≠ 0) : (intMatrix B).det ≠ 0 := by
  choose f u hfu using h
  have key : intMatrix A
      = (Matrix.of fun i k => if k = f i then ((u i : ℤˣ) : ℤ) else 0) * intMatrix B := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (f i)]
    · show ((A i) j).val = (if f i = f i then ((u i : ℤˣ) : ℤ) else 0) * ((B (f i)) j).val
      rw [hfu i, if_pos rfl]; rfl
    · intro k _ hk
      show (if k = f i then ((u i : ℤˣ) : ℤ) else 0) * _ = 0
      rw [if_neg hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  intro hB
  apply hA
  rw [key, Matrix.det_mul, hB, mul_zero]

theorem dir_injective (A : Square z n) (hA : (intMatrix A).det ≠ 0) :
    Function.Injective (fun i => direction (A i)) := by
  intro i j hij
  by_contra hne
  obtain ⟨u, hu⟩ := dir_exact hij
  apply hA
  have h1 : intMatrix A i = ((u : ℤˣ) : ℤ) • intMatrix A j := by
    funext k
    show ((A i) k).val = ((u : ℤˣ) : ℤ) * ((A j) k).val
    rw [← hu]; rfl
  have h2 : intMatrix A = (intMatrix A).updateRow i (((u : ℤˣ) : ℤ) • intMatrix A j) := by
    rw [← h1]; exact (Matrix.updateRow_eq_self _ _).symm
  rw [h2, Matrix.det_updateRow_smul, Matrix.det_zero_of_row_eq hne, mul_zero]
  rw [Matrix.updateRow_self, Matrix.updateRow_ne (Ne.symm hne)]

/-! ### Row direction sets -/

noncomputable def rowDirs (A : Square z n) : Finset (Direction z n) :=
  Finset.univ.image (fun i => direction (A i))

theorem card_rowDirs (A : Square z n) (hA : (intMatrix A).det ≠ 0) : (rowDirs A).card = n := by
  rw [rowDirs, Finset.card_image_of_injective _ (dir_injective A hA)]
  simp

theorem dir_rep (s : Finset (Direction z n)) (h : s.card = n) (i : Fin n) :
    direction (representativeMatrix s h i) = ((s.equivFinOfCardEq h).symm i).val :=
  Quotient.out_eq _

theorem rowDirs_rep (s : Finset (Direction z n)) (h : s.card = n) :
    rowDirs (representativeMatrix s h) = s := by
  ext d
  simp only [rowDirs, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rw [dir_rep]; exact ((s.equivFinOfCardEq h).symm i).2
  · intro hd
    refine ⟨s.equivFinOfCardEq h ⟨d, hd⟩, ?_⟩
    rw [dir_rep]; simp

theorem basisTest_rowDirs (A : Square z n) (hA : (intMatrix A).det ≠ 0) :
    basisTest (rowDirs A) := by
  refine ⟨card_rowDirs A hA, ?_⟩
  apply det_ne_of_rows A _ _ hA
  intro i
  have hmem : direction (A i) ∈ rowDirs A := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨(rowDirs A).equivFinOfCardEq (card_rowDirs A hA) ⟨_, hmem⟩, ?_⟩
  have h1 : direction (A i) = direction (representativeMatrix (rowDirs A) (card_rowDirs A hA)
      ((rowDirs A).equivFinOfCardEq (card_rowDirs A hA) ⟨_, hmem⟩)) := by
    rw [dir_rep]; simp
  obtain ⟨u, hu⟩ := dir_exact h1
  exact ⟨u, hu.symm⟩

/-! ### Column action on matrices -/

def colT (c : Signed n) (A : Square z n) : Square z n := Matrix.of fun i => col c (A i)

theorem intMatrix_colT (c : Signed n) (A : Square z n) :
    intMatrix (colT c A)
      = intMatrix A * (Matrix.of fun k j => if k = c.perm.symm j then ((c.sign j : ℤˣ) : ℤ) else 0) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (c.perm.symm j)]
  · show ((c.sign j : ℤˣ) : ℤ) * ((A i) (c.perm.symm j)).val
      = ((A i) (c.perm.symm j)).val * (if c.perm.symm j = c.perm.symm j then ((c.sign j : ℤˣ) : ℤ) else 0)
    rw [if_pos rfl, mul_comm]
  · intro k _ hk
    show _ * (if k = c.perm.symm j then ((c.sign j : ℤˣ) : ℤ) else 0) = 0
    rw [if_neg hk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem colT_inv (c : Signed n) (A : Square z n) : colT c⁻¹ (colT c A) = A := by
  funext i
  show col c⁻¹ (col c (A i)) = A i
  rw [← col_mul, inv_mul_cancel, col_one]

theorem colT_det (c : Signed n) (A : Square z n) (hA : (intMatrix A).det ≠ 0) :
    (intMatrix (colT c A)).det ≠ 0 := by
  intro h0
  apply hA
  rw [← colT_inv c A, intMatrix_colT, Matrix.det_mul, h0, zero_mul]

theorem rowDirs_colT (c : Signed n) (A : Square z n) :
    rowDirs (colT c A) = (rowDirs A).image (colDirection c) := by
  ext d
  simp only [rowDirs, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩

theorem rowDirs_transform (r c : Signed n) (A : Square z n) :
    rowDirs (transform r c A) = (rowDirs A).image (colDirection c) := by
  rw [← rowDirs_colT]
  have key : ∀ i, direction (transform r c A i) = direction (colT c A (r.perm.symm i)) :=
    fun i => Quotient.sound ⟨r.sign i, rfl⟩
  ext d
  simp only [rowDirs, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨r.perm.symm i, (key i).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨r.perm k, ?_⟩
    rw [key, Equiv.symm_apply_apply]

theorem basisTest_image (g : Signed n) {s : Finset (Direction z n)} (hs : basisTest s) :
    basisTest (s.image (colDirection g)) := by
  obtain ⟨h, hd⟩ := hs
  have := basisTest_rowDirs (colT g (representativeMatrix s h)) (colT_det g _ hd)
  rwa [rowDirs_colT, rowDirs_rep] at this

theorem exists_transform (A B : Square z n) (hB : (intMatrix B).det ≠ 0) (c : Signed n)
    (h : rowDirs B = (rowDirs A).image (colDirection c)) : ∃ r : Signed n, transform r c A = B := by
  have h1 : ∀ i, ∃ k, ∃ u : ℤˣ, u • col c (A k) = B i := by
    intro i
    have hm : direction (B i) ∈ rowDirs B := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [h, ← rowDirs_colT] at hm
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hm
    obtain ⟨u, hu⟩ := dir_exact hk.symm
    exact ⟨k, u, hu⟩
  choose f u hfu using h1
  have finj : Function.Injective f := by
    intro i j hij
    apply dir_injective B hB
    show direction (B i) = direction (B j)
    rw [← hfu i, ← hfu j, dir_smul, dir_smul, hij]
  have fbij : Function.Bijective f := Finite.injective_iff_bijective.mp finj
  refine ⟨⟨(Equiv.ofBijective f fbij).symm, u⟩, ?_⟩
  exact Matrix.ext fun i j => congrFun (hfu i) j

/-! ### The action on passing sets and the bijection with classes -/

abbrev X (z : Bool) (n : ℕ) := {s : Finset (Direction z n) // basisTest s}

noncomputable instance : MulAction (Signed n) (X z n) where
  smul g s := ⟨s.1.image (colDirection g), basisTest_image g s.2⟩
  one_smul s := Subtype.ext (by
    show s.1.image (colDirection (1 : Signed n)) = s.1
    have : colDirection (z := z) (1 : Signed n) = id := funext colDir_one
    rw [this, Finset.image_id])
  mul_smul g h s := Subtype.ext (by
    show s.1.image (colDirection (g * h)) = (s.1.image (colDirection h)).image (colDirection g)
    rw [Finset.image_image]
    congr 1
    funext d
    exact colDir_mul g h d)

theorem smul_val (g : Signed n) (s : X z n) : (g • s).1 = s.1.image (colDirection g) := rfl

noncomputable def toOrbit : Classes z n → MulAction.orbitRel.Quotient (Signed n) (X z n) :=
  Quot.lift (fun A => Quotient.mk _ ⟨rowDirs A.1, basisTest_rowDirs A.1 A.2⟩) (by
    rintro A B ⟨r, c, h⟩
    refine (Quotient.sound ?_).symm
    refine ⟨c, Subtype.ext ?_⟩
    show (rowDirs A.1).image (colDirection c) = rowDirs B.1
    rw [← h, rowDirs_transform])

theorem toOrbit_bijective : Function.Bijective (toOrbit (z := z) (n := n)) := by
  constructor
  · intro a b
    induction a using Quot.inductionOn with | _ A => ?_
    induction b using Quot.inductionOn with | _ B => ?_
    intro hab
    obtain ⟨g, hg⟩ := Quotient.exact hab
    have hg' : rowDirs A.1 = (rowDirs B.1).image (colDirection g) := (congrArg Subtype.val hg).symm
    obtain ⟨r, hr⟩ := exists_transform B.1 A.1 A.2 g hg'
    exact (Quot.sound ⟨r, g, hr⟩).symm
  · intro q
    induction q using Quotient.inductionOn with | _ s => ?_
    obtain ⟨s, h, hd⟩ := s
    refine ⟨Quot.mk _ ⟨representativeMatrix s h, hd⟩, ?_⟩
    exact congrArg (Quotient.mk _) (Subtype.ext (rowDirs_rep s h))

theorem card_signed : Fintype.card (Signed n) = 2 ^ n * n.factorial := by
  rw [Fintype.card_congr (signedEquiv n), Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin, mul_comm]

theorem fixed_count (g : Signed n) :
    fixedBasisCount z g = Nat.card (MulAction.fixedBy (X z n) g) := by
  unfold fixedBasisCount
  apply Nat.card_congr
  exact
    { toFun := fun s => ⟨⟨s.1, s.2.1⟩, Subtype.ext s.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end OMA.P415003

theorem OMA.solution : type_of% @OMA.S_mo_415003.main := by
  intro n z
  classical
  open OMA.P415003 OMA.S_mo_415003 in
  rw [Nat.card_eq_of_bijective _ (toOrbit_bijective (z := z) (n := n))]
  let : ∀ g : OMA.S_mo_415003.Signed n,
      Fintype (MulAction.fixedBy (OMA.P415003.X z n) g) := fun g => Fintype.ofFinite _
  let : Fintype (Quotient (MulAction.orbitRel (OMA.S_mo_415003.Signed n) (OMA.P415003.X z n))) :=
    Fintype.ofFinite _
  have burn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (OMA.S_mo_415003.Signed n) (OMA.P415003.X z n)
  have hsum : ∑ g : OMA.S_mo_415003.Signed n, OMA.S_mo_415003.fixedBasisCount z g
      = ∑ g : OMA.S_mo_415003.Signed n,
          Fintype.card (MulAction.fixedBy (OMA.P415003.X z n) g) :=
    Finset.sum_congr rfl fun g _ => by
      rw [OMA.P415003.fixed_count, Nat.card_eq_fintype_card]
  rw [hsum, burn, OMA.P415003.card_signed, Nat.card_eq_fintype_card]
  exact (Nat.mul_div_cancel _ (by positivity)).symm
