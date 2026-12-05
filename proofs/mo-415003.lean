import OMAStatements.S_mo_415003
import Mathlib

namespace OMA.P415003

open OMA.S_mo_415003

variable {z : Bool} {n : ℕ}

set_option synthInstance.maxHeartbeats 400000 in
instance instMulS : Mul (Signed n) :=
  ⟨fun g h => ⟨g.perm * h.perm, fun i => g.sign i * h.sign (g.perm.symm i)⟩⟩
set_option synthInstance.maxHeartbeats 400000 in
instance instOneS : One (Signed n) := ⟨⟨1, fun _ => 1⟩⟩
set_option synthInstance.maxHeartbeats 400000 in
instance instInvS : Inv (Signed n) := ⟨fun g => ⟨g.perm⁻¹, fun i => (g.sign (g.perm i))⁻¹⟩⟩

set_option synthInstance.maxHeartbeats 400000 in
theorem mul_perm (g h : Signed n) : (g * h).perm = g.perm * h.perm := rfl
set_option synthInstance.maxHeartbeats 400000 in
theorem mul_sign (g h : Signed n) (i : Fin n) :
    (g * h).sign i = g.sign i * h.sign (g.perm.symm i) := rfl
set_option synthInstance.maxHeartbeats 400000 in
theorem one_perm : (1 : Signed n).perm = 1 := rfl
set_option synthInstance.maxHeartbeats 400000 in
theorem one_sign (i : Fin n) : (1 : Signed n).sign i = 1 := rfl
set_option synthInstance.maxHeartbeats 400000 in
theorem inv_perm (g : Signed n) : g⁻¹.perm = g.perm⁻¹ := rfl
set_option synthInstance.maxHeartbeats 400000 in
theorem inv_sign (g : Signed n) (i : Fin n) : g⁻¹.sign i = (g.sign (g.perm i))⁻¹ := rfl

set_option synthInstance.maxHeartbeats 400000 in
theorem sext {g h : Signed n} (h1 : g.perm = h.perm) (h2 : ∀ i, g.sign i = h.sign i) : g = h := by
  cases g; cases h
  simp only at h1 h2
  subst h1
  congr
  funext i
  exact h2 i

set_option synthInstance.maxHeartbeats 400000 in
instance grp : Group (Signed n) where
  mul_assoc a b c := sext (by simp only [mul_perm, mul_assoc]) (fun i => by
    simp only [mul_sign, mul_perm, Equiv.Perm.mul_def, Equiv.symm_trans_apply, mul_assoc])
  one_mul a := sext (by simp only [mul_perm, one_perm, one_mul]) (fun i => by
    simp only [mul_sign, one_sign, one_perm, one_mul]; rfl)
  mul_one a := sext (by simp only [mul_perm, one_perm, mul_one]) (fun i => by
    simp only [mul_sign, one_sign, mul_one])
  inv_mul_cancel a := sext (by simp only [mul_perm, inv_perm, one_perm, inv_mul_cancel]) (fun i => by
    show (a.sign (a.perm i))⁻¹ * a.sign (a.perm i) = 1
    exact inv_mul_cancel _)

set_option synthInstance.maxHeartbeats 400000 in
theorem smul_val (u : ℤˣ) (x : Entry z) : (u • x).val = (u : ℤ) * x.val := rfl

set_option synthInstance.maxHeartbeats 400000 in
theorem col_one (v : Row z n) : col (1 : Signed n) v = v := by
  funext i
  apply Subtype.ext
  simp [col, smul_val, one_sign, one_perm, Equiv.Perm.one_symm]

set_option synthInstance.maxHeartbeats 400000 in
theorem col_mul (g h : Signed n) (v : Row z n) : col (g * h) v = col g (col h v) := by
  funext i
  apply Subtype.ext
  simp only [col, smul_val, mul_sign, mul_perm, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
    Units.val_mul]
  ring

set_option synthInstance.maxHeartbeats 400000 in
theorem colDir_mk (g : Signed n) (v : Row z n) :
    colDirection g (direction v) = direction (col g v) := rfl

set_option synthInstance.maxHeartbeats 400000 in
theorem colDir_one : colDirection (1 : Signed n) = (id : Direction z n → Direction z n) := by
  funext d
  induction d using Quotient.ind with | _ v => ?_
  exact congrArg direction (col_one v)

set_option synthInstance.maxHeartbeats 400000 in
theorem colDir_mul (g h : Signed n) :
    colDirection (g * h) = (colDirection g ∘ colDirection h : Direction z n → Direction z n) := by
  funext d
  induction d using Quotient.ind with | _ v => ?_
  exact congrArg direction (col_mul g h v)

set_option synthInstance.maxHeartbeats 400000 in
theorem dir_smul (u : ℤˣ) (v : Row z n) : direction (u • v) = direction v :=
  Quotient.sound ⟨u, rfl⟩

set_option synthInstance.maxHeartbeats 400000 in
theorem dir_eq {v w : Row z n} (h : direction v = direction w) : ∃ u : ℤˣ, u • w = v := by
  have := Quotient.exact h
  exact this

set_option synthInstance.maxHeartbeats 400000 in
theorem det_transform (r c : Signed n) (A : Square z n) :
    ∃ u : ℤˣ, (intMatrix (transform r c A)).det = u * (intMatrix A).det := by
  have hM : intMatrix (transform r c A) =
      Matrix.diagonal (fun i => ((r.sign i : ℤˣ) : ℤ)) *
        ((intMatrix A).submatrix r.perm.symm id).submatrix id c.perm.symm *
        Matrix.diagonal (fun j => ((c.sign j : ℤˣ) : ℤ)) := by
    ext i j
    simp only [intMatrix, transform, col, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, id, smul_val, Pi.smul_apply]
    ring
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Matrix.det_permute', Matrix.det_permute]
  refine ⟨(∏ i, r.sign i) * Equiv.Perm.sign c.perm.symm * Equiv.Perm.sign r.perm.symm *
    (∏ j, c.sign j), ?_⟩
  push_cast
  ring

set_option synthInstance.maxHeartbeats 400000 in
theorem det_transform_ne (r c : Signed n) (A : Square z n) :
    (intMatrix (transform r c A)).det ≠ 0 ↔ (intMatrix A).det ≠ 0 := by
  obtain ⟨u, hu⟩ := det_transform r c A
  rw [hu]
  constructor
  · intro h h0; exact h (by rw [h0, mul_zero])
  · intro h h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact u.ne_zero h1
    · exact h h1

set_option synthInstance.maxHeartbeats 400000 in
def dirs (A : Square z n) : Fin n → Direction z n := fun i => direction (A i)

set_option synthInstance.maxHeartbeats 400000 in
theorem dirs_transform (r c : Signed n) (A : Square z n) (i : Fin n) :
    dirs (transform r c A) i = colDirection c (dirs A (r.perm.symm i)) := by
  show direction (r.sign i • col c (A (r.perm.symm i))) = _
  rw [dir_smul]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
theorem transform_r1 (r : Signed n) (M : Square z n) :
    transform r 1 M = Matrix.of (fun i => r.sign i • M (r.perm.symm i)) := by
  funext i
  simp only [transform, Matrix.of_apply, col_one]

set_option synthInstance.maxHeartbeats 400000 in
theorem transform_comp (r g : Signed n) (B : Square z n) :
    transform r 1 (transform 1 g B) = transform r g B := by
  rw [transform_r1]
  funext i j
  simp only [transform, Matrix.of_apply, one_sign, one_perm, one_smul]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
theorem exists_r (M N : Square z n) (e : Equiv.Perm (Fin n))
    (h : ∀ i, dirs N i = dirs M (e i)) : ∃ r : Signed n, transform r 1 M = N := by
  choose u hu using fun i => dir_eq (h i)
  refine ⟨⟨e.symm, u⟩, ?_⟩
  rw [transform_r1]
  funext i
  simp only [Matrix.of_apply, Equiv.symm_symm]
  exact hu i

set_option synthInstance.maxHeartbeats 400000 in
theorem dirs_inj (A : Square z n) (hA : (intMatrix A).det ≠ 0) : Function.Injective (dirs A) := by
  classical
  intro i j hij
  by_contra hne
  obtain ⟨u, hu⟩ := dir_eq hij.symm
  -- hu : u • A i = A j
  let r : Signed n := ⟨1, Function.update (fun _ => 1) j u⁻¹⟩
  apply hA
  rw [← det_transform_ne r 1 A] at hA
  exfalso
  apply hA
  apply Matrix.det_zero_of_row_eq hne
  rw [transform_r1]
  funext k
  simp only [intMatrix, Matrix.map_apply, Matrix.of_apply]
  have hri : r.sign i = 1 := by simp [r, Function.update_of_ne hne]
  have hrj : r.sign j = u⁻¹ := by simp [r]
  rw [hri, hrj]
  show ((1 : ℤˣ) • A (Equiv.symm (1 : Equiv.Perm (Fin n)) i) k).val = (u⁻¹ • A (Equiv.symm (1 : Equiv.Perm (Fin n)) j) k).val
  simp only [Equiv.Perm.one_symm, Equiv.Perm.one_apply, one_smul]
  rw [← hu]
  show (A i k).val = (u⁻¹ • (u • A i) k).val
  rw [smul_val, show ((u • A i) k) = u • A i k from rfl, smul_val, ← mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_mul]

set_option synthInstance.maxHeartbeats 400000 in
theorem exists_e (M N : Square z n) (hM : Function.Injective (dirs M))
    (hN : Function.Injective (dirs N)) (hR : Set.range (dirs N) ⊆ Set.range (dirs M)) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, dirs N i = dirs M (e i) := by
  choose e' he' using fun i => hR (Set.mem_range_self (f := dirs N) i)
  have hinj : Function.Injective e' := by
    intro i j hij
    apply hN
    rw [← he' i, ← he' j, hij]
  refine ⟨Equiv.ofBijective e' (Finite.injective_iff_bijective.1 hinj), fun i => ?_⟩
  exact (he' i).symm

set_option synthInstance.maxHeartbeats 400000 in
theorem det_ne_of_dirs (M N : Square z n) (e : Equiv.Perm (Fin n))
    (h : ∀ i, dirs N i = dirs M (e i)) :
    (intMatrix N).det ≠ 0 ↔ (intMatrix M).det ≠ 0 := by
  obtain ⟨r, hr⟩ := exists_r M N e h
  rw [← hr, det_transform_ne]

set_option synthInstance.maxHeartbeats 400000 in
theorem dirs_rep (s : Finset (Direction z n)) (h : s.card = n) (i : Fin n) :
    dirs (representativeMatrix s h) i = ((s.equivFinOfCardEq h).symm i).val := by
  show direction (((s.equivFinOfCardEq h).symm i).val.out) = _
  exact Quotient.out_eq _

set_option synthInstance.maxHeartbeats 400000 in
theorem dirs_rep_inj (s : Finset (Direction z n)) (h : s.card = n) :
    Function.Injective (dirs (representativeMatrix s h)) := by
  intro i j hij
  rw [dirs_rep, dirs_rep] at hij
  exact (s.equivFinOfCardEq h).symm.injective (Subtype.ext hij)

set_option synthInstance.maxHeartbeats 400000 in
open Classical in
theorem basis_of (A : Square z n) (hA : (intMatrix A).det ≠ 0) :
    basisTest (Finset.univ.image (dirs A)) := by
  classical
  have hc : (Finset.univ.image (dirs A)).card = n := by
    rw [Finset.card_image_of_injective _ (dirs_inj A hA), Finset.card_univ, Fintype.card_fin]
  refine ⟨hc, ?_⟩
  obtain ⟨e, he⟩ := exists_e A (representativeMatrix _ hc) (dirs_inj A hA) (dirs_rep_inj _ hc)
    (by
      rintro _ ⟨i, rfl⟩
      rw [dirs_rep]
      have := ((Finset.univ.image (dirs A)).equivFinOfCardEq hc).symm i |>.2
      obtain ⟨y, _, hy⟩ := Finset.mem_image.1 this
      exact ⟨y, hy⟩)
  exact (det_ne_of_dirs _ _ e he).2 hA

set_option synthInstance.maxHeartbeats 400000 in
abbrev Bases (z : Bool) (n : ℕ) := {s : Finset (Direction z n) // basisTest s}

set_option synthInstance.maxHeartbeats 400000 in
open Classical in
theorem image_transform (r c : Signed n) (A : Square z n) :
    Finset.univ.image (dirs (transform r c A)) =
      (Finset.univ.image (dirs A)).image (colDirection c) := by
  ext d
  simp only [Finset.mem_image, Finset.mem_univ, true_and, dirs_transform]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨dirs A (r.perm.symm i), ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨r.perm j, by simp⟩

set_option synthInstance.maxHeartbeats 400000 in
open Classical in
theorem image_rep (s : Finset (Direction z n)) (h : s.card = n) :
    Finset.univ.image (dirs (representativeMatrix s h)) = s := by
  ext d
  simp only [Finset.mem_image, Finset.mem_univ, true_and, dirs_rep]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((s.equivFinOfCardEq h).symm i).2
  · intro hd
    exact ⟨s.equivFinOfCardEq h ⟨d, hd⟩, by simp⟩

set_option synthInstance.maxHeartbeats 400000 in
open Classical in
theorem basis_image (g : Signed n) (s : Bases z n) : basisTest (s.1.image (colDirection g)) := by
  obtain ⟨h, hd⟩ := s.2
  have := basis_of (transform 1 g (representativeMatrix s.1 h)) ((det_transform_ne _ _ _).2 hd)
  rw [image_transform, image_rep] at this
  exact this

set_option synthInstance.maxHeartbeats 400000 in
open Classical in
noncomputable instance act : MulAction (Signed n) (Bases z n) where
  smul g s := ⟨s.1.image (colDirection g), basis_image g s⟩
  one_smul s := Subtype.ext (by
    show s.1.image (colDirection 1) = s.1
    rw [colDir_one, Finset.image_id])
  mul_smul g h s := Subtype.ext (by
    show s.1.image (colDirection (g * h)) = (s.1.image (colDirection h)).image (colDirection g)
    rw [colDir_mul, Finset.image_image])

set_option synthInstance.maxHeartbeats 400000 in
open Classical in
noncomputable def Phi (A : Valid z n) : Bases z n := ⟨Finset.univ.image (dirs A.1), basis_of A.1 A.2⟩

set_option synthInstance.maxHeartbeats 400000 in
open Classical in
theorem Phi_transform (r c : Signed n) (A B : Valid z n) (hB : transform r c A.1 = B.1) :
    c • Phi A = Phi B := by
  apply Subtype.ext
  show (Finset.univ.image (dirs A.1)).image (colDirection c) = Finset.univ.image (dirs B.1)
  rw [← hB, image_transform]

set_option synthInstance.maxHeartbeats 400000 in
open Classical in
noncomputable def toOrb : Classes z n → MulAction.orbitRel.Quotient (Signed n) (Bases z n) :=
  Quot.lift (fun A => (⟦Phi A⟧ : MulAction.orbitRel.Quotient (Signed n) (Bases z n))) (by
    rintro A B ⟨r, c, h⟩
    apply Quotient.sound
    exact ⟨c⁻¹, by rw [← Phi_transform r c A B h]; exact inv_smul_smul c _⟩)

set_option synthInstance.maxHeartbeats 400000 in
open Classical in
theorem toOrb_inj : Function.Injective (toOrb (z := z) (n := n)) := by
  intro x y hxy
  induction x using Quot.ind with | _ A => ?_
  induction y using Quot.ind with | _ B => ?_
  have h0 : (⟦Phi A⟧ : MulAction.orbitRel.Quotient (Signed n) (Bases z n)) = ⟦Phi B⟧ := hxy
  obtain ⟨g, hg⟩ := Quotient.exact h0
  have hT : (intMatrix (transform 1 g B.1)).det ≠ 0 := (det_transform_ne _ _ _).2 B.2
  have himg : Finset.univ.image (dirs (transform 1 g B.1)) = Finset.univ.image (dirs A.1) := by
    rw [image_transform]
    exact congrArg Subtype.val hg
  obtain ⟨e, he⟩ := exists_e (transform 1 g B.1) A.1 (dirs_inj _ hT) (dirs_inj _ A.2) (by
    rintro _ ⟨i, rfl⟩
    have : dirs A.1 i ∈ Finset.univ.image (dirs (transform 1 g B.1)) := by
      rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simpa using this)
  obtain ⟨r, hr⟩ := exists_r _ _ e he
  rw [transform_comp] at hr
  exact (Quot.sound ⟨r, g, hr⟩).symm

set_option synthInstance.maxHeartbeats 400000 in
open Classical in
theorem toOrb_surj : Function.Surjective (toOrb (z := z) (n := n)) := by
  intro q
  induction q using Quotient.ind with | _ s => ?_
  obtain ⟨h, hd⟩ := s.2
  refine ⟨Quot.mk _ ⟨representativeMatrix s.1 h, hd⟩, ?_⟩
  show (⟦Phi _⟧ : MulAction.orbitRel.Quotient (Signed n) (Bases z n)) = ⟦s⟧
  congr 1
  exact Subtype.ext (image_rep s.1 h)

set_option synthInstance.maxHeartbeats 400000 in
theorem cardG : Nat.card (Signed n) = 2 ^ n * n.factorial := by
  rw [Nat.card_congr (signedEquiv n), Nat.card_prod, Nat.card_perm, Nat.card_fun]
  simp [Nat.card_eq_fintype_card, Fintype.card_units_int, mul_comm]

set_option synthInstance.maxHeartbeats 400000 in
open Classical in
theorem main' (n : ℕ) (z : Bool) : Nat.card (Classes z n) =
    (∑ g : Signed n, fixedBasisCount z g) / (2 ^ n * n.factorial) := by
  have hbij : Function.Bijective (toOrb (z := z) (n := n)) := ⟨toOrb_inj, toOrb_surj⟩
  rw [Nat.card_eq_of_bijective _ hbij]
  have : Fintype (Bases z n) := Fintype.ofFinite _
  have : ∀ g : Signed n, Fintype (MulAction.fixedBy (Bases z n) g) := fun g => Fintype.ofFinite _
  have : Fintype (Quotient (MulAction.orbitRel (Signed n) (Bases z n))) := Fintype.ofFinite _
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Signed n) (Bases z n)
  have hfix : ∀ g : Signed n,
      fixedBasisCount z g = Fintype.card (MulAction.fixedBy (Bases z n) g) := by
    intro g
    rw [← Nat.card_eq_fintype_card]
    unfold fixedBasisCount
    apply Nat.card_congr
    exact
      { toFun := fun s => ⟨⟨s.1, s.2.1⟩, Subtype.ext s.2.2⟩
        invFun := fun b => ⟨b.1.1, b.1.2, congrArg Subtype.val b.2⟩
        left_inv := fun s => rfl
        right_inv := fun b => rfl }
  simp_rw [hfix]
  rw [hB, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, cardG,
    Nat.mul_div_cancel _ (by positivity)]

end OMA.P415003

theorem OMA.solution : type_of% @OMA.S_mo_415003.main := fun n z => OMA.P415003.main' n z
