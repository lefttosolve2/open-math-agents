import OMAStatements.S_mo_415003
import Mathlib

open OMA.S_mo_415003

namespace L2b

open Classical

variable {z : Bool} {n : ℕ}

instance : One (Signed n) := ⟨⟨1, fun _ => 1⟩⟩
instance : Mul (Signed n) :=
  ⟨fun g h => ⟨g.perm * h.perm, fun i => g.sign i * h.sign (g.perm.symm i)⟩⟩
instance : Inv (Signed n) := ⟨fun g => ⟨g.perm⁻¹, fun i => (g.sign (g.perm i))⁻¹⟩⟩

theorem sext (g h : Signed n) (hp : g.perm = h.perm) (hs : g.sign = h.sign) : g = h := by
  obtain ⟨p, s⟩ := g
  obtain ⟨p', s'⟩ := h
  dsimp only at hp hs
  subst hp hs
  rfl

instance : Group (Signed n) := Group.ofLeftAxioms
  (fun a b c => sext _ _ (mul_assoc _ _ _) (by
    funext i
    show a.sign i * b.sign (a.perm.symm i) * c.sign ((a.perm * b.perm).symm i) =
      a.sign i * (b.sign (a.perm.symm i) * c.sign (b.perm.symm (a.perm.symm i)))
    rw [mul_assoc]; rfl))
  (fun a => sext _ _ (one_mul _) (by
    funext i
    show (1 : ℤˣ) * a.sign i = a.sign i
    rw [one_mul]))
  (fun a => sext _ _ (inv_mul_cancel _) (by
    funext i
    show (a.sign (a.perm i))⁻¹ * a.sign (a.perm i) = 1
    exact inv_mul_cancel _))

theorem col_one (v : Row z n) : col (1 : Signed n) v = v := by
  funext i
  show (1 : ℤˣ) • v i = v i
  rw [one_smul]

theorem col_mul (g h : Signed n) (v : Row z n) : col (g * h) v = col g (col h v) := by
  funext i
  show (g.sign i * h.sign (g.perm.symm i)) • v (h.perm.symm (g.perm.symm i)) =
    g.sign i • (h.sign (g.perm.symm i) • v (h.perm.symm (g.perm.symm i)))
  rw [mul_smul]

theorem colDir_mk (g : Signed n) (v : Row z n) :
    colDirection g (direction v) = direction (col g v) := rfl

theorem colDir_one (d : Direction z n) : colDirection (1 : Signed n) d = d := by
  refine Quotient.inductionOn d (fun v => ?_)
  show colDirection 1 (direction v) = direction v
  rw [colDir_mk, col_one]

theorem colDir_mul (g h : Signed n) (d : Direction z n) :
    colDirection (g * h) d = colDirection g (colDirection h d) := by
  refine Quotient.inductionOn d (fun v => ?_)
  show colDirection (g * h) (direction v) = colDirection g (colDirection h (direction v))
  rw [colDir_mk, colDir_mk, colDir_mk, col_mul]

instance (priority := high) rowMA : MulAction ℤˣ (Row z n) := by
  exact Pi.mulAction _

instance (priority := high) rowSMul : SMul ℤˣ (Row z n) := (rowMA (z := z) (n := n)).toSMul

theorem dir_smul (u : ℤˣ) (v : Row z n) : direction (u • v : Row z n) = direction v :=
  Quotient.sound (show (u • v : Row z n) ∈ MulAction.orbit ℤˣ v from ⟨u, rfl⟩)

theorem det_transform (r c : Signed n) (A : Square z n) :
    (intMatrix (transform r c A)).det ≠ 0 ↔ (intMatrix A).det ≠ 0 := by
  have h : intMatrix (transform r c A) = Matrix.of (fun i j => ((r.sign i : ℤˣ) : ℤ) *
      (Matrix.of (fun i j => ((c.sign j : ℤˣ) : ℤ) *
        (((intMatrix A).submatrix r.perm.symm id).submatrix id c.perm.symm) i j)) i j) := by
    ext i j; rfl
  have e1 := Matrix.det_mul_column (fun i => ((r.sign i : ℤˣ) : ℤ))
    (Matrix.of (fun i j => ((c.sign j : ℤˣ) : ℤ) *
        (((intMatrix A).submatrix r.perm.symm id).submatrix id c.perm.symm) i j))
  have e2 := Matrix.det_mul_row (fun j => ((c.sign j : ℤˣ) : ℤ))
    (((intMatrix A).submatrix r.perm.symm id).submatrix id c.perm.symm)
  have e3 := Matrix.det_permute' c.perm.symm ((intMatrix A).submatrix r.perm.symm id)
  have e4 := Matrix.det_permute r.perm.symm (intMatrix A)
  rw [h, e1, e2, e3, e4]
  simp [Finset.prod_eq_zero_iff]

theorem dir_inj (A : Square z n) (hA : (intMatrix A).det ≠ 0) :
    Function.Injective (fun i => direction (A i)) := by
  intro i j hij
  by_contra hne
  apply hA
  have h1 : A i ∈ MulAction.orbit ℤˣ (A j) := Quotient.exact hij
  obtain ⟨u, hu⟩ := h1
  have hrow : ∀ k, intMatrix A i k = (u : ℤ) * intMatrix A j k := by
    intro k
    have h2 : A i k = u • A j k := (congrFun hu k).symm
    show (A i k).val = (u : ℤ) * (A j k).val
    rw [h2]; rfl
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact Matrix.det_zero_of_row_eq hne (by funext k; simpa using hrow k)
  · rw [← Matrix.det_updateRow_add_self _ hne]
    exact Matrix.det_eq_zero_of_row_eq_zero i (by intro k; simp [hrow k])

theorem perm_exists {D : Type} (f g : Fin n → D) (hf : Function.Injective f)
    (h : ∀ i, ∃ j, f i = g j) : ∃ σ : Equiv.Perm (Fin n), ∀ i, f i = g (σ i) := by
  choose τ hτ using h
  have hinj : Function.Injective τ := by
    intro a b hab
    apply hf
    rw [hτ a, hτ b, hab]
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj), hτ⟩

theorem transform_exists (A B : Square z n) (c : Signed n) (σ : Equiv.Perm (Fin n))
    (h : ∀ i, direction (A i) = colDirection c (direction (B (σ i)))) :
    ∃ r : Signed n, transform r c B = A := by
  have h2 : ∀ i, ∃ u : ℤˣ, (u • col c (B (σ i)) : Row z n) = A i := by
    intro i
    have h1 : A i ∈ MulAction.orbit ℤˣ (col c (B (σ i))) := Quotient.exact (h i)
    exact h1
  choose u hu using h2
  refine ⟨⟨σ.symm, u⟩, ?_⟩
  funext i
  show (u i • col c (B (σ i)) : Row z n) = A i
  exact hu i

noncomputable def rowDirs (A : Square z n) : Finset (Direction z n) :=
  Finset.univ.image (fun i => direction (A i))

theorem rowDirs_transform (r c : Signed n) (A : Square z n) :
    rowDirs (transform r c A) = (rowDirs A).image (colDirection c) := by
  ext d
  simp only [rowDirs, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨direction (A (r.perm.symm i)), ⟨_, rfl⟩, ?_⟩
    rw [colDir_mk]
    exact (dir_smul (r.sign i) _).symm
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨r.perm j, ?_⟩
    have h1 : transform r c A (r.perm j) = (r.sign (r.perm j) • col c (A j) : Row z n) := by
      show (r.sign (r.perm j) • col c (A (r.perm.symm (r.perm j))) : Row z n) = _
      rw [Equiv.symm_apply_apply]
    rw [h1, dir_smul, colDir_mk]

theorem basisTest_of (A : Square z n) (hA : (intMatrix A).det ≠ 0) : basisTest (rowDirs A) := by
  have hcard : (rowDirs A).card = n := by
    rw [rowDirs, Finset.card_image_of_injective _ (dir_inj A hA), Finset.card_univ,
      Fintype.card_fin]
  refine ⟨hcard, ?_⟩
  obtain ⟨σ, hσ⟩ := perm_exists
    (fun i => ((((rowDirs A).equivFinOfCardEq hcard).symm i).val : Direction z n))
    (fun j => direction (A j))
    (fun a b hab => ((rowDirs A).equivFinOfCardEq hcard).symm.injective (Subtype.ext hab))
    (fun i => by
      have h3 := (((rowDirs A).equivFinOfCardEq hcard).symm i).2
      simp only [rowDirs, Finset.mem_image, Finset.mem_univ, true_and] at h3
      obtain ⟨j, hj⟩ := h3
      exact ⟨j, hj.symm⟩)
  obtain ⟨r, hr⟩ := transform_exists (representativeMatrix (rowDirs A) hcard) A 1 σ (fun i => by
    rw [colDir_one]
    show direction ((((rowDirs A).equivFinOfCardEq hcard).symm i).val.out) = _
    exact (Quotient.out_eq _).trans (hσ i))
  rw [← hr]
  exact (det_transform r 1 A).mpr hA

theorem rowDirs_rep (s : Finset (Direction z n)) (h : s.card = n) :
    rowDirs (representativeMatrix s h) = s := by
  ext d
  simp only [rowDirs, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    have h1 : direction (representativeMatrix s h i) = ((s.equivFinOfCardEq h).symm i).val :=
      Quotient.out_eq _
    rw [h1]; exact ((s.equivFinOfCardEq h).symm i).2
  · intro hd
    refine ⟨s.equivFinOfCardEq h ⟨d, hd⟩, ?_⟩
    have h1 : direction (representativeMatrix s h (s.equivFinOfCardEq h ⟨d, hd⟩)) =
        ((s.equivFinOfCardEq h).symm (s.equivFinOfCardEq h ⟨d, hd⟩)).val := Quotient.out_eq _
    rw [h1, Equiv.symm_apply_apply]

theorem basisTest_image (g : Signed n) (s : Finset (Direction z n)) (hs : basisTest s) :
    basisTest (s.image (colDirection g)) := by
  obtain ⟨h, hdet⟩ := hs
  have h1 := basisTest_of (transform 1 g (representativeMatrix s h))
    ((det_transform 1 g _).mpr hdet)
  rwa [rowDirs_transform, rowDirs_rep] at h1

abbrev Om (z : Bool) (n : ℕ) := {s : Finset (Direction z n) // basisTest s}

noncomputable instance : MulAction (Signed n) (Om z n) where
  smul g s := ⟨s.1.image (colDirection g), basisTest_image g s.1 s.2⟩
  one_smul s := Subtype.ext (by
    show s.1.image (colDirection 1) = s.1
    rw [show (colDirection (1 : Signed n) : Direction z n → Direction z n) = id from
      funext colDir_one, Finset.image_id])
  mul_smul g h s := Subtype.ext (by
    show s.1.image (colDirection (g * h)) = (s.1.image (colDirection h)).image (colDirection g)
    rw [Finset.image_image, show (colDirection (g * h) : Direction z n → Direction z n) =
      colDirection g ∘ colDirection h from funext (colDir_mul g h)])

theorem smul_val (g : Signed n) (s : Om z n) : (g • s).1 = s.1.image (colDirection g) := rfl

noncomputable def Phi (A : Valid z n) : Om z n := ⟨rowDirs A.1, basisTest_of A.1 A.2⟩

theorem card_classes : Nat.card (Classes z n) =
    Nat.card (MulAction.orbitRel.Quotient (Signed n) (Om z n)) := by
  let F : Classes z n → MulAction.orbitRel.Quotient (Signed n) (Om z n) :=
    Quot.lift (fun A => Quotient.mk (MulAction.orbitRel (Signed n) (Om z n)) (Phi A)) (by
      rintro A B ⟨r, c, h⟩
      apply Quotient.sound
      show Phi A ∈ MulAction.orbit (Signed n) (Phi B)
      have h1 : Phi B = c • Phi A := Subtype.ext (by
        show rowDirs B.1 = (rowDirs A.1).image (colDirection c)
        rw [← h, rowDirs_transform])
      refine ⟨c⁻¹, ?_⟩
      show c⁻¹ • Phi B = Phi A
      rw [h1, inv_smul_smul])
  apply Nat.card_congr
  apply Equiv.ofBijective F
  constructor
  · intro a b
    refine Quot.inductionOn a (fun A => ?_)
    refine Quot.inductionOn b (fun B => ?_)
    intro hab
    have h1 : Phi A ∈ MulAction.orbit (Signed n) (Phi B) := Quotient.exact hab
    obtain ⟨g, hg⟩ := h1
    have hg' : (rowDirs B.1).image (colDirection g) = rowDirs A.1 := congrArg Subtype.val hg
    obtain ⟨σ, hσ⟩ := perm_exists (fun i => direction (A.1 i))
      (fun j => colDirection g (direction (B.1 j))) (dir_inj A.1 A.2) (fun i => by
        have h3 : direction (A.1 i) ∈ rowDirs A.1 := by
          simp only [rowDirs, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨i, rfl⟩
        rw [← hg'] at h3
        simp only [rowDirs, Finset.mem_image, Finset.mem_univ, true_and] at h3
        obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h3
        exact ⟨j, hj.symm⟩)
    obtain ⟨r, hr⟩ := transform_exists A.1 B.1 g σ hσ
    exact (Quot.sound ⟨r, g, hr⟩).symm
  · intro y
    refine Quotient.inductionOn y (fun s => ?_)
    obtain ⟨h, hdet⟩ := s.2
    refine ⟨Quot.mk _ ⟨representativeMatrix s.1 h, hdet⟩, ?_⟩
    show Quotient.mk (MulAction.orbitRel (Signed n) (Om z n))
      (Phi ⟨representativeMatrix s.1 h, hdet⟩) = Quotient.mk _ s
    congr 1
    exact Subtype.ext (rowDirs_rep s.1 h)

theorem fixed_card (g : Signed n) :
    fixedBasisCount z g = Nat.card (MulAction.fixedBy (Om z n) g) := by
  unfold fixedBasisCount
  exact Nat.card_congr
    { toFun := fun s => ⟨⟨s.1, s.2.1⟩,
        show g • (⟨s.1, s.2.1⟩ : Om z n) = ⟨s.1, s.2.1⟩ from Subtype.ext s.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end L2b

theorem OMA.solution : type_of% @OMA.S_mo_415003.main := by
  intro n z
  classical
  have : ∀ g : Signed n, Fintype (MulAction.fixedBy (L2b.Om z n) g) :=
    fun g => Fintype.ofFinite _
  have : Fintype (MulAction.orbitRel.Quotient (Signed n) (L2b.Om z n)) := Fintype.ofFinite _
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Signed n) (L2b.Om z n)
  have hG : Fintype.card (Signed n) = n.factorial * 2 ^ n := by
    rw [Fintype.card_congr (signedEquiv n), Fintype.card_prod, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin]
  have hs : (∑ g : Signed n, fixedBasisCount z g) =
      ∑ g : Signed n, Fintype.card (MulAction.fixedBy (L2b.Om z n) g) :=
    Finset.sum_congr rfl (fun g _ => by rw [L2b.fixed_card, Nat.card_eq_fintype_card])
  rw [hs, hB, hG, L2b.card_classes, Nat.card_eq_fintype_card, mul_comm (2 ^ n) _]
  exact (Nat.mul_div_cancel _ (by positivity)).symm
