import OMAStatements.S_mo_187588
import Mathlib

open Matrix

def OMA.Bm : Matrix (Fin 6) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  Matrix.of fun k a => Sum.elim ![![1,1,0,0,0,0], ![0,0,0,1,1,0]]
    ![![0,1,1,0,0,0], ![0,0,0,0,1,1]] a k

def OMA.Dm : Matrix (Fin 2 ⊕ Fin 2) (Fin 6) (ZMod 2) :=
  Matrix.of fun a k => Sum.elim ![![0,1,1,0,0,0], ![0,0,0,0,1,1]]
    ![![1,1,0,0,0,0], ![0,0,0,1,1,0]] a k

def OMA.Om : Matrix (Fin 6) (Fin 1) (ZMod 2) := Matrix.of fun _ _ => 1
def OMA.Zm : Matrix (Fin 6) (Fin 1) (ZMod 2) := Matrix.of fun k _ => ![0,0,0,1,1,1] k
def OMA.Vm : Matrix (Fin 6) (Fin 1) (ZMod 2) := Matrix.of fun k _ => ![1,1,1,0,0,0] k

theorem OMA.BD : OMA.Bm * OMA.Dm = 1 + OMA.Om * OMA.Zmᵀ + OMA.Vm * OMA.Omᵀ := by decide
theorem OMA.BJB : OMA.Bm * Matrix.J (Fin 2) (ZMod 2) * OMA.Bmᵀ =
    1 + OMA.Om * OMA.Zmᵀ + OMA.Vm * OMA.Omᵀ := by decide
theorem OMA.DO : OMA.Dm * OMA.Om = 0 := by decide
theorem OMA.OB : OMA.Omᵀ * OMA.Bm = 0 := by decide
theorem OMA.ODt : OMA.Omᵀ * OMA.Dmᵀ = 0 := by decide
theorem OMA.DDt : OMA.Dm * OMA.Dmᵀ = Matrix.J (Fin 2) (ZMod 2) := by decide
theorem OMA.DB : OMA.Dm * OMA.Bm = 1 := by decide

def OMA.Pm (σ : Equiv.Perm (Fin 6)) : Matrix (Fin 6) (Fin 6) (ZMod 2) := (σ⁻¹).toPEquiv.toMatrix

theorem OMA.Pm_mul (σ τ : Equiv.Perm (Fin 6)) : OMA.Pm (σ * τ) = OMA.Pm σ * OMA.Pm τ := by
  unfold OMA.Pm
  rw [_root_.mul_inv_rev, Equiv.Perm.mul_def, Equiv.toPEquiv_trans, PEquiv.toMatrix_trans]

theorem OMA.Pm_one : OMA.Pm 1 = 1 := by
  unfold OMA.Pm
  rw [inv_one, Equiv.Perm.one_def, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

theorem OMA.Pm_O (σ : Equiv.Perm (Fin 6)) : OMA.Pm σ * OMA.Om = OMA.Om := by
  unfold OMA.Pm
  rw [PEquiv.toMatrix_toPEquiv_mul]
  rfl

theorem OMA.O_Pm (σ : Equiv.Perm (Fin 6)) : OMA.Omᵀ * OMA.Pm σ = OMA.Omᵀ := by
  unfold OMA.Pm
  rw [PEquiv.mul_toMatrix_toPEquiv]
  rfl

theorem OMA.Pm_Pmt (σ : Equiv.Perm (Fin 6)) : OMA.Pm σ * (OMA.Pm σ)ᵀ = 1 := by
  unfold OMA.Pm
  rw [← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, ← PEquiv.toMatrix_trans,
    ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

theorem OMA.BD_mul {n : Type} (X : Matrix (Fin 6) n (ZMod 2)) :
    OMA.Bm * (OMA.Dm * X) = X + OMA.Om * (OMA.Zmᵀ * X) + OMA.Vm * (OMA.Omᵀ * X) := by
  rw [← Matrix.mul_assoc, OMA.BD, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_assoc]

theorem OMA.BJB_mul {n : Type} (X : Matrix (Fin 6) n (ZMod 2)) :
    OMA.Bm * (Matrix.J (Fin 2) (ZMod 2) * (OMA.Bmᵀ * X)) =
      X + OMA.Om * (OMA.Zmᵀ * X) + OMA.Vm * (OMA.Omᵀ * X) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, OMA.BJB, Matrix.add_mul, Matrix.add_mul,
    Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc]

theorem OMA.DO_mul {n : Type} (X : Matrix (Fin 1) n (ZMod 2)) : OMA.Dm * (OMA.Om * X) = 0 := by
  rw [← Matrix.mul_assoc, OMA.DO, Matrix.zero_mul]

theorem OMA.PO_mul (σ : Equiv.Perm (Fin 6)) {n : Type} (X : Matrix (Fin 1) n (ZMod 2)) :
    OMA.Pm σ * (OMA.Om * X) = OMA.Om * X := by
  rw [← Matrix.mul_assoc, OMA.Pm_O]

theorem OMA.OP_mul (σ : Equiv.Perm (Fin 6)) {n : Type} (X : Matrix (Fin 6) n (ZMod 2)) :
    OMA.Omᵀ * (OMA.Pm σ * X) = OMA.Omᵀ * X := by
  rw [← Matrix.mul_assoc, OMA.O_Pm]

theorem OMA.OPt_mul (σ : Equiv.Perm (Fin 6)) {n : Type} (X : Matrix (Fin 6) n (ZMod 2)) :
    OMA.Omᵀ * ((OMA.Pm σ)ᵀ * X) = OMA.Omᵀ * X := by
  rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, OMA.Pm_O]

theorem OMA.PPt_mul (σ : Equiv.Perm (Fin 6)) {n : Type} (X : Matrix (Fin 6) n (ZMod 2)) :
    OMA.Pm σ * ((OMA.Pm σ)ᵀ * X) = X := by
  rw [← Matrix.mul_assoc, OMA.Pm_Pmt, Matrix.one_mul]

def OMA.Nm (σ : Equiv.Perm (Fin 6)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  OMA.Dm * OMA.Pm σ * OMA.Bm

theorem OMA.Nm_mul (σ τ : Equiv.Perm (Fin 6)) : OMA.Nm (σ * τ) = OMA.Nm σ * OMA.Nm τ := by
  unfold OMA.Nm
  rw [OMA.Pm_mul]
  simp only [Matrix.mul_assoc, OMA.BD_mul, Matrix.mul_add, OMA.PO_mul, OMA.DO_mul, OMA.OP_mul,
    OMA.OB, Matrix.mul_zero, add_zero]

theorem OMA.Nm_mem (σ : Equiv.Perm (Fin 6)) :
    OMA.Nm σ ∈ Matrix.symplecticGroup (Fin 2) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff]
  unfold OMA.Nm
  simp only [Matrix.transpose_mul, Matrix.mul_assoc, OMA.BJB_mul, Matrix.mul_add, OMA.PO_mul,
    OMA.DO_mul, OMA.OPt_mul, OMA.ODt, Matrix.mul_zero, add_zero, OMA.PPt_mul, OMA.DDt]

def OMA.Nhom : Equiv.Perm (Fin 6) →* Matrix.symplecticGroup (Fin 2) (ZMod 2) where
  toFun σ := ⟨OMA.Nm σ, OMA.Nm_mem σ⟩
  map_one' := by
    apply Subtype.ext
    show OMA.Nm 1 = 1
    unfold OMA.Nm
    rw [OMA.Pm_one, Matrix.mul_one, OMA.DB]
  map_mul' σ τ := by
    apply Subtype.ext
    exact OMA.Nm_mul σ τ

def OMA.ix : Fin 2 ⊕ Fin 2 → ℕ := Sum.elim (fun a => a.val) (fun a => a.val + 2)

def OMA.mk (n : ℕ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  Matrix.of fun i j => if n.testBit (4 * OMA.ix i + OMA.ix j) then 1 else 0

def OMA.gN : Fin 28 → ℕ := ![4680, 4681, 4684, 4685, 4740, 4742, 4748, 4750, 4804, 4805, 4808,
  4809, 5160, 5161, 5164, 5165, 5176, 5177, 5180, 5181, 5224, 5225, 5228, 5229, 5240, 5241, 5244,
  5245]

def OMA.hN : Fin 28 → ℕ := ![4680, 37448, 12872, 45640, 8520, 9544, 9032, 10056, 12616, 47432,
  4936, 39752, 5160, 37928, 21544, 54312, 5288, 38056, 21672, 54440, 5224, 37992, 21608, 54376,
  5352, 38120, 21736, 54504]

theorem OMA.gh : ∀ k : Fin 28, OMA.mk (OMA.gN k) * OMA.mk (OMA.hN k) = 1 := by
  decide +kernel

theorem OMA.hg : ∀ k : Fin 28, OMA.mk (OMA.hN k) * OMA.mk (OMA.gN k) = 1 := by
  decide +kernel

theorem OMA.gdist : ∀ k l : Fin 28,
    OMA.mk (OMA.gN k) * Matrix.J (Fin 2) (ZMod 2) * (OMA.mk (OMA.gN k))ᵀ =
      OMA.mk (OMA.gN l) * Matrix.J (Fin 2) (ZMod 2) * (OMA.mk (OMA.gN l))ᵀ → k = l := by
  decide +kernel

def OMA.gU (k : Fin 28) : Matrix.GeneralLinearGroup (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  ⟨OMA.mk (OMA.gN k), OMA.mk (OMA.hN k), OMA.gh k, OMA.hg k⟩

def OMA.spU (A : Matrix.symplecticGroup (Fin 2) (ZMod 2)) :
    Matrix.GeneralLinearGroup (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  ⟨A, ((A⁻¹ : Matrix.symplecticGroup (Fin 2) (ZMod 2)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)),
    congrArg Subtype.val (mul_inv_cancel A), congrArg Subtype.val (inv_mul_cancel A)⟩

theorem OMA.congr_key (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2))
    (B : Matrix.symplecticGroup (Fin 2) (ZMod 2)) :
    (g * (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2))) * Matrix.J (Fin 2) (ZMod 2) *
      (g * (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)))ᵀ =
      g * Matrix.J (Fin 2) (ZMod 2) * gᵀ := by
  have hB := SymplecticGroup.mem_iff.mp B.2
  calc (g * (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2))) * Matrix.J (Fin 2) (ZMod 2) *
      (g * (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)))ᵀ
      = g * ((B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * Matrix.J (Fin 2) (ZMod 2) *
          (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2))ᵀ) * gᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = g * Matrix.J (Fin 2) (ZMod 2) * gᵀ := by rw [hB]

theorem OMA.Phi_inj : Function.Injective
    (fun p : Matrix.symplecticGroup (Fin 2) (ZMod 2) × Fin 28 => OMA.gU p.2 * OMA.spU p.1) := by
  rintro ⟨A, k⟩ ⟨A', l⟩ h
  have hv : OMA.mk (OMA.gN k) * (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) =
      OMA.mk (OMA.gN l) * (A' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) :=
    congrArg Units.val h
  have hkl : k = l := OMA.gdist k l (by rw [← OMA.congr_key _ A, hv, OMA.congr_key _ A'])
  subst hkl
  have h2 : OMA.spU A = OMA.spU A' := mul_left_cancel h
  have h3 : (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) = A' := congrArg Units.val h2
  exact Prod.ext (Subtype.ext h3) rfl

theorem OMA.card_GL : Nat.card (Matrix.GeneralLinearGroup (Fin 2 ⊕ Fin 2) (ZMod 2)) = 20160 := by
  rw [Nat.card_congr (Units.mapEquiv (Matrix.reindexRingEquiv (ZMod 2) (finSumFinEquiv (m := 2) (n := 2))).toMulEquiv).toEquiv,
    Matrix.card_GL_field]
  simp [Fin.prod_univ_four, ZMod.card]

theorem OMA.card_Sp_le : Nat.card (Matrix.symplecticGroup (Fin 2) (ZMod 2)) ≤ 720 := by
  have h1 := Nat.card_le_card_of_injective _ OMA.Phi_inj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 28), Fintype.card_fin, OMA.card_GL] at h1
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.Nm_inj : ∀ σ : Equiv.Perm (Fin 6), OMA.Nm σ = 1 → σ = 1 := by
  decide +kernel

theorem OMA.Nhom_bij : Function.Bijective OMA.Nhom := by
  apply Function.Injective.bijective_of_nat_card_le
  · rw [injective_iff_map_eq_one]
    intro σ h
    exact OMA.Nm_inj σ (congrArg Subtype.val h)
  · have h6 : Nat.card (Equiv.Perm (Fin 6)) = 720 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    rw [h6]
    exact OMA.card_Sp_le

theorem OMA.solution : type_of% @OMA.S_mo_187588.main := by
  exact ⟨(MulEquiv.ofBijective OMA.Nhom OMA.Nhom_bij).symm⟩
