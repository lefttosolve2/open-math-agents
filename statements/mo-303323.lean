import Mathlib

/-!
# Symmetry group of the totally nonnegative Grassmannian `Gr_{tnn}(k, n)`

Source: https://mathoverflow.net/questions/303323

The question asks:
*What is the symmetry group of the totally nonnegative Grassmannian `Gr_{tnn}(k, n)`?
[The latter consists of those elements of the Grassmannian that can be represented by
`k × n`-matrices all of whose `k × k`-minors have non-negative determinants and `k < n`.]*

Conventions and formalization:
* For `1 ≤ k < n`, the real Grassmannian `Gr(k, n)` consists of `k`-dimensional subspaces of `ℝ^n`
  (`Submodule ℝ (Fin n → ℝ)` with `Module.finrank ℝ V = k`), and `GrTnn k n` is the subset of
  subspaces representable as the row space of a `k × n` real matrix all of whose `k × k` minors
  (indexed by `k`-element column subsets in increasing order) are nonnegative.
* `GL_n(ℝ)` acts on subspaces of `ℝ^n` by right multiplication of row vectors (`v ↦ v ᵥ* g`),
  inducing an action of the projective linear group `PGL n = GL_n(ℝ) / Z(GL_n(ℝ))` on `Gr(k, n)`.
  `SymPGL k n ≤ PGL n` is the stabilizer of `GrTnn k n` in `PGL n`, and
  `SymPO k n = SymPGL k n ⊓ orthPGL n` is the orthogonal (Riemannian symmetric-space) symmetry
  group inside `PO(n) = O(n) / {±I_n} ≤ PGL n`.
* `PosTorus n = (Fin n → NNRealˣ) ⧸ constPos` is the `(n - 1)`-dimensional positive diagonal torus,
  with `Equiv.Perm (Fin n)` and `DihedralGroup n` acting by permuting coordinates.
* `main` classifies both `SymPGL k n` and `SymPO k n` for all `1 ≤ k < n`:
  - When `k = 1` or `k = n - 1`, `SymPGL k n ≃* PosTorus n ⋊ S_n` and `SymPO k n ≃* S_n`.
  - When `2 ≤ k ≤ n - 2`, `SymPGL k n ≃* PosTorus n ⋊ D_n` and `SymPO k n ≃* D_n`.
-/

namespace OMA.S_mo_303323

open Matrix

/-- The row space of a `k × n` real matrix `A`. -/
def rowSpace {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range A)

/-- The `k × k` minor of `A` on the `k`-element column subset `I` (in increasing order). -/
def minor {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (I : Finset (Fin n)) (hI : I.card = k) : ℝ :=
  (A.submatrix id (I.orderEmbOfFin hI)).det

/-- The totally nonnegative Grassmannian `Gr_{tnn}(k, n)`. -/
def GrTnn (k n : ℕ) : Set (Submodule ℝ (Fin n → ℝ)) :=
  {V | Module.finrank ℝ V = k ∧
    ∃ A : Matrix (Fin k) (Fin n) ℝ, rowSpace A = V ∧
      ∀ (I : Finset (Fin n)) (hI : I.card = k), 0 ≤ minor A I hI}

/-- Right action of `GL_n(ℝ)` on subspaces of `ℝ^n` via row-vector multiplication. -/
def actGL {n : ℕ} (g : GL (Fin n) ℝ) (V : Submodule ℝ (Fin n → ℝ)) :
    Submodule ℝ (Fin n → ℝ) :=
  V.map (Matrix.vecMulLinear g.val)

/-- The subgroup of `GL_n(ℝ)` preserving `Gr_{tnn}(k, n)` in both directions. -/
def SymGL (k n : ℕ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {g | ∀ V, V ∈ GrTnn k n ↔ actGL g V ∈ GrTnn k n}
  one_mem' V :=
    have h1 : Matrix.vecMulLinear (1 : Matrix (Fin n) (Fin n) ℝ) = LinearMap.id :=
      LinearMap.ext fun v => Matrix.vecMul_one v
    (congrArg (· ∈ GrTnn k n) (show actGL (1 : GL (Fin n) ℝ) V = V from
      (congrArg (V.map ·) h1).trans (Submodule.map_id V))).symm.to_iff
  mul_mem' {g h} hg hh V :=
    have hcomp :
        Matrix.vecMulLinear (g * h).val =
          (Matrix.vecMulLinear h.val).comp (Matrix.vecMulLinear g.val) :=
      LinearMap.ext fun v => (Matrix.vecMul_vecMul v g.val h.val).symm
    (hg V).trans ((hh (actGL g V)).trans
      (congrArg (· ∈ GrTnn k n)
        (show actGL h (actGL g V) = actGL (g * h) V from
          ((Submodule.map_comp _ _ V).symm.trans (congrArg (V.map ·) hcomp.symm)))).to_iff)
  inv_mem' {g} hg V :=
    have hcomp :
        Matrix.vecMulLinear (g⁻¹ * g).val =
          (Matrix.vecMulLinear g.val).comp (Matrix.vecMulLinear g⁻¹.val) :=
      LinearMap.ext fun v => (Matrix.vecMul_vecMul v g⁻¹.val g.val).symm
    have h1 : Matrix.vecMulLinear (1 : Matrix (Fin n) (Fin n) ℝ) = LinearMap.id :=
      LinearMap.ext fun v => Matrix.vecMul_one v
    have hinv : actGL g (actGL g⁻¹ V) = V :=
      (Submodule.map_comp _ _ V).symm.trans
        ((congrArg (V.map ·) (hcomp.symm.trans
          ((congrArg (fun u : GL (Fin n) ℝ => Matrix.vecMulLinear u.val) (inv_mul_cancel g)).trans
            h1))).trans (Submodule.map_id V))
    (congrArg (· ∈ GrTnn k n) hinv.symm).to_iff.trans (hg (actGL g⁻¹ V)).symm

/-- The projective general linear group `PGL_n(ℝ) = GL_n(ℝ) / Z(GL_n(ℝ))`. -/
abbrev PGL (n : ℕ) :=
  GL (Fin n) ℝ ⧸ Subgroup.center (GL (Fin n) ℝ)

/-- The projective linear symmetry group of `Gr_{tnn}(k, n)` inside `PGL_n(ℝ)`. -/
def SymPGL (k n : ℕ) : Subgroup (PGL n) :=
  (SymGL k n).map (QuotientGroup.mk' (Subgroup.center (GL (Fin n) ℝ)))

/-- The orthogonal subgroup `O(n) ≤ GL_n(ℝ)`. -/
def orthGL (n : ℕ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {g | g.val * g.valᵀ = 1}
  one_mem' := (congrArg (1 * ·) Matrix.transpose_one).trans (Matrix.mul_one 1)
  mul_mem' {g h} hg hh :=
    show (g.val * h.val) * (g.val * h.val)ᵀ = 1 from
      (congrArg ((g.val * h.val) * ·) (Matrix.transpose_mul g.val h.val)).trans
        ((Matrix.mul_assoc g.val h.val (h.valᵀ * g.valᵀ)).trans
          ((congrArg (g.val * ·) ((Matrix.mul_assoc h.val h.valᵀ g.valᵀ).symm.trans
            ((congrArg (· * g.valᵀ) hh).trans (Matrix.one_mul g.valᵀ)))).trans hg))
  inv_mem' {g} hg :=
    have hgt : g⁻¹.val = g.valᵀ :=
      (Matrix.mul_one g⁻¹.val).symm.trans
        ((congrArg (g⁻¹.val * ·) hg.symm).trans
          ((Matrix.mul_assoc g⁻¹.val g.val g.valᵀ).symm.trans
            ((congrArg (· * g.valᵀ) (show g⁻¹.val * g.val = 1 from
              congrArg Units.val (inv_mul_cancel g))).trans (Matrix.one_mul g.valᵀ))))
    show g⁻¹.val * g⁻¹.valᵀ = 1 from
      (congrArg (g⁻¹.val * ·)
        ((congrArg Matrix.transpose hgt).trans (Matrix.transpose_transpose g.val))).trans
        (show g⁻¹.val * g.val = 1 from congrArg Units.val (inv_mul_cancel g))

/-- The projective orthogonal group `PO(n) = O(n) / {±I_n}` inside `PGL_n(ℝ)`. -/
def orthPGL (n : ℕ) : Subgroup (PGL n) :=
  (orthGL n).map (QuotientGroup.mk' (Subgroup.center (GL (Fin n) ℝ)))

/-- The orthogonal (Riemannian symmetric-space) symmetry group of `Gr_{tnn}(k, n)`. -/
def SymPO (k n : ℕ) : Subgroup (PGL n) :=
  SymPGL k n ⊓ orthPGL n

/-- Constant positive vectors in `Fin n → NNRealˣ`. -/
def constPosHom (n : ℕ) : NNRealˣ →* (Fin n → NNRealˣ) where
  toFun c _ := c
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The `(n - 1)`-dimensional positive diagonal torus `(ℝ_{>0})^n / ℝ_{>0}`. -/
abbrev PosTorus (n : ℕ) :=
  (Fin n → NNRealˣ) ⧸ (constPosHom n).range

/-- Coordinate-permutation automorphism of `Fin n → NNRealˣ`. -/
def permPosVecHom (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (Fin n → NNRealˣ) →* (Fin n → NNRealˣ) where
  toFun d i := d (σ⁻¹ i)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Coordinate-permutation endomorphism of `PosTorus n`. -/
def permPosTorusHom (n : ℕ) (σ : Equiv.Perm (Fin n)) : PosTorus n →* PosTorus n :=
  QuotientGroup.map (constPosHom n).range (constPosHom n).range (permPosVecHom n σ)
    fun _ ⟨c, hc⟩ => ⟨c, hc ▸ rfl⟩

/-- Left action of `Equiv.Perm (Fin n)` on `PosTorus n` by coordinate permutation. -/
def permAction (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (PosTorus n) where
  toFun σ :=
    { toFun := permPosTorusHom n σ
      invFun := permPosTorusHom n σ⁻¹
      left_inv := Quotient.ind fun d =>
        congrArg QuotientGroup.mk (funext fun i => congrArg d (Equiv.apply_symm_apply σ⁻¹ i))
      right_inv := Quotient.ind fun d =>
        congrArg QuotientGroup.mk (funext fun i => congrArg d (Equiv.symm_apply_apply σ⁻¹ i))
      map_mul' := (permPosTorusHom n σ).map_mul }
  map_one' := MulEquiv.ext (Quotient.ind fun _ => rfl)
  map_mul' _ _ := MulEquiv.ext (Quotient.ind fun _ => rfl)

/-- Action of `DihedralGroup (m + 1)` on `ZMod (m + 1)` by rotations and reflections. -/
def dihedralZModHom (m : ℕ) : DihedralGroup (m + 1) →* Equiv.Perm (ZMod (m + 1)) where
  toFun
    | DihedralGroup.r i => Equiv.subRight i
    | DihedralGroup.sr i => Equiv.subLeft i
  map_one' := Equiv.ext fun x => sub_zero x
  map_mul' a b := match a, b with
    | DihedralGroup.r i, DihedralGroup.r j =>
      Equiv.ext fun x => (congrArg (x - ·) (add_comm i j)).trans (sub_sub x j i).symm
    | DihedralGroup.r i, DihedralGroup.sr j =>
      Equiv.ext fun x => (sub_right_comm j x i).symm
    | DihedralGroup.sr i, DihedralGroup.r j =>
      Equiv.ext fun x => (sub_sub_eq_add_sub i x j).symm
    | DihedralGroup.sr i, DihedralGroup.sr j =>
      Equiv.ext fun x =>
        (sub_sub_eq_add_sub x j i).trans
          ((congrArg (· - j) (add_comm x i)).trans (sub_sub_eq_add_sub i j x).symm)

/-- Canonical homomorphism `DihedralGroup n →* Equiv.Perm (Fin n)`. -/
def dihedralToPerm : (n : ℕ) → DihedralGroup n →* Equiv.Perm (Fin n)
  | 0 => 1
  | m + 1 =>
    let e : Fin (m + 1) ≃ ZMod (m + 1) := (ZMod.finEquiv (m + 1)).toEquiv
    MonoidHom.comp
      ({ toFun := fun (p : Equiv.Perm (ZMod (m + 1))) => e.trans (p.trans e.symm)
         map_one' := Equiv.ext fun x => e.symm_apply_apply x
         map_mul' := fun p q => Equiv.ext fun x =>
           congrArg e.symm (congrArg p (e.apply_symm_apply (q (e x))).symm) } :
        Equiv.Perm (ZMod (m + 1)) →* Equiv.Perm (Fin (m + 1)))
      (dihedralZModHom m)

/-- Left action of `DihedralGroup n` on `PosTorus n` by cyclic shifts and reflections. -/
def dihedralAction (n : ℕ) : DihedralGroup n →* MulAut (PosTorus n) :=
  (permAction n).comp (dihedralToPerm n)

/-- Complete classification of the projective linear symmetry group `SymPGL k n ≤ PGL_n(ℝ)` and
the orthogonal symmetry group `SymPO k n ≤ PO(n)` of `Gr_{tnn}(k, n)` for all `1 ≤ k < n`. -/
theorem main :
    ∀ (k n : ℕ), 1 ≤ k → k < n →
      ((k = 1 ∨ k = n - 1) →
        Nonempty (SymPGL k n ≃* PosTorus n ⋊[permAction n] Equiv.Perm (Fin n)) ∧
        Nonempty (SymPO k n ≃* Equiv.Perm (Fin n))) ∧
      ((2 ≤ k ∧ k ≤ n - 2) →
        Nonempty (SymPGL k n ≃* PosTorus n ⋊[dihedralAction n] DihedralGroup n) ∧
        Nonempty (SymPO k n ≃* DihedralGroup n)) := by
  sorry

end OMA.S_mo_303323
