import Mathlib

/-!
# MathOverflow 509933: Hochschild homology of ring of invariants

Reference: https://mathoverflow.net/questions/509933/hochschild-homology-of-ring-of-invariants

Question (Stefan Dawydiak): Let $A$ be a smooth $\mathbb{C}$-algebra and $G$ a finite group acting
on $A$. Is the Hochschild homology of the ring of invariants $A^G$ equal to the $G$-invariants of
the module of Kähler differential forms $\Omega^*(A)^G$?

We formalize the degreewise assertion that for every finite group $G$ acting on a smooth
$\mathbb{C}$-algebra $A$, and every degree $n \in \mathbb{N}$, there is a $\mathbb{C}$-linear
isomorphism $\mathrm{HH}_n(A^G) \simeq_{\mathbb{C}} (\Omega^n_{A/\mathbb{C}})^G$.
-/

namespace OMA.S_mo_509933

open scoped TensorProduct

noncomputable section

/-- The subalgebra of `G`-invariants in a `ℂ`-algebra `A`. -/
def invariantSubalgebra (G A : Type) [Group G] [CommRing A] [Algebra ℂ A]
    [MulSemiringAction G A] [SMulCommClass G ℂ A] : Subalgebra ℂ A where
  carrier := MulAction.fixedPoints G A
  mul_mem' {x y} hx hy g := by rw [smul_mul', hx g, hy g]
  add_mem' {x y} hx hy g := by rw [smul_add, hx g, hy g]
  algebraMap_mem' c g := by rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

/-- The `n`-th Hochschild chain module `B^{⊗ (n + 1)}` over `ℂ`. -/
abbrev hochschildChain (B : Type) [CommRing B] [Algebra ℂ B] (n : ℕ) : Type :=
  ⨂[ℂ] (_ : Fin (n + 1)), B

/-- The `i`-th inner face map (`0 ≤ i ≤ n`) as a `ℂ`-multilinear map on `B^{n+2}`. -/
def hochschildFace (B : Type) [CommRing B] [Algebra ℂ B] (n : ℕ) (i : Fin (n + 1)) :
    MultilinearMap ℂ (fun _ : Fin (n + 2) => B) (hochschildChain B n) where
  toFun x := PiTensorProduct.tprod ℂ fun j : Fin (n + 1) =>
    if j.val < i.val then x j.castSucc
    else if j.val = i.val then x j.castSucc * x j.succ
    else x j.succ
  map_update_add' := by
    intro _ x k y₁ y₂
    classical
    by_cases hk1 : k.val < i.val
    · let j₀ : Fin (n + 1) := ⟨k.val, by omega⟩
      have hrewrite (z : B) :
          (fun j : Fin (n + 1) =>
            if j.val < i.val then Function.update x k z j.castSucc
            else if j.val = i.val then
              Function.update x k z j.castSucc * Function.update x k z j.succ
            else Function.update x k z j.succ) =
          Function.update (fun j : Fin (n + 1) =>
            if j.val < i.val then x j.castSucc
            else if j.val = i.val then x j.castSucc * x j.succ
            else x j.succ) j₀ z := by
        ext j
        dsimp only [j₀]
        simp only [Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> first | rfl | exact absurd ‹_› (by omega)
      rw [congrArg (PiTensorProduct.tprod ℂ) (hrewrite (y₁ + y₂)),
        congrArg (PiTensorProduct.tprod ℂ) (hrewrite y₁),
        congrArg (PiTensorProduct.tprod ℂ) (hrewrite y₂),
        (PiTensorProduct.tprod ℂ).map_update_add]
    · by_cases hk2 : k.val = i.val
      · have hrewrite (z : B) :
            (fun j : Fin (n + 1) =>
              if j.val < i.val then Function.update x k z j.castSucc
              else if j.val = i.val then
                Function.update x k z j.castSucc * Function.update x k z j.succ
              else Function.update x k z j.succ) =
            Function.update (fun j : Fin (n + 1) =>
              if j.val < i.val then x j.castSucc
              else if j.val = i.val then x j.castSucc * x j.succ
              else x j.succ) i (z * x i.succ) := by
          ext j
          simp only [Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> first | rfl | exact absurd ‹_› (by omega) |
            (have hji : j = i := Fin.ext (by omega); subst hji; rfl)
        rw [congrArg (PiTensorProduct.tprod ℂ) (hrewrite (y₁ + y₂)),
          congrArg (PiTensorProduct.tprod ℂ) (hrewrite y₁),
          congrArg (PiTensorProduct.tprod ℂ) (hrewrite y₂),
          add_mul, (PiTensorProduct.tprod ℂ).map_update_add]
      · by_cases hk3 : k.val = i.val + 1
        · have hrewrite (z : B) :
              (fun j : Fin (n + 1) =>
                if j.val < i.val then Function.update x k z j.castSucc
                else if j.val = i.val then
                  Function.update x k z j.castSucc * Function.update x k z j.succ
                else Function.update x k z j.succ) =
              Function.update (fun j : Fin (n + 1) =>
                if j.val < i.val then x j.castSucc
                else if j.val = i.val then x j.castSucc * x j.succ
                else x j.succ) i (x i.castSucc * z) := by
            ext j
            simp only [Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
            split_ifs <;> first | rfl | exact absurd ‹_› (by omega) |
              (have hji : j = i := Fin.ext (by omega); subst hji; rfl)
          rw [congrArg (PiTensorProduct.tprod ℂ) (hrewrite (y₁ + y₂)),
            congrArg (PiTensorProduct.tprod ℂ) (hrewrite y₁),
            congrArg (PiTensorProduct.tprod ℂ) (hrewrite y₂),
            mul_add, (PiTensorProduct.tprod ℂ).map_update_add]
        · let j₀ : Fin (n + 1) := ⟨k.val - 1, by omega⟩
          have hrewrite (z : B) :
              (fun j : Fin (n + 1) =>
                if j.val < i.val then Function.update x k z j.castSucc
                else if j.val = i.val then
                  Function.update x k z j.castSucc * Function.update x k z j.succ
                else Function.update x k z j.succ) =
              Function.update (fun j : Fin (n + 1) =>
                if j.val < i.val then x j.castSucc
                else if j.val = i.val then x j.castSucc * x j.succ
                else x j.succ) j₀ z := by
            ext j
            dsimp only [j₀]
            simp only [Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
            split_ifs <;> first | rfl | exact absurd ‹_› (by omega)
          rw [congrArg (PiTensorProduct.tprod ℂ) (hrewrite (y₁ + y₂)),
            congrArg (PiTensorProduct.tprod ℂ) (hrewrite y₁),
            congrArg (PiTensorProduct.tprod ℂ) (hrewrite y₂),
            (PiTensorProduct.tprod ℂ).map_update_add]
  map_update_smul' := by
    intro _ x k r y
    classical
    by_cases hk1 : k.val < i.val
    · let j₀ : Fin (n + 1) := ⟨k.val, by omega⟩
      have hrewrite (z : B) :
          (fun j : Fin (n + 1) =>
            if j.val < i.val then Function.update x k z j.castSucc
            else if j.val = i.val then
              Function.update x k z j.castSucc * Function.update x k z j.succ
            else Function.update x k z j.succ) =
          Function.update (fun j : Fin (n + 1) =>
            if j.val < i.val then x j.castSucc
            else if j.val = i.val then x j.castSucc * x j.succ
            else x j.succ) j₀ z := by
        ext j
        dsimp only [j₀]
        simp only [Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> first | rfl | exact absurd ‹_› (by omega)
      rw [congrArg (PiTensorProduct.tprod ℂ) (hrewrite (r • y)),
        congrArg (PiTensorProduct.tprod ℂ) (hrewrite y),
        (PiTensorProduct.tprod ℂ).map_update_smul]
    · by_cases hk2 : k.val = i.val
      · have hrewrite (z : B) :
            (fun j : Fin (n + 1) =>
              if j.val < i.val then Function.update x k z j.castSucc
              else if j.val = i.val then
                Function.update x k z j.castSucc * Function.update x k z j.succ
              else Function.update x k z j.succ) =
            Function.update (fun j : Fin (n + 1) =>
              if j.val < i.val then x j.castSucc
              else if j.val = i.val then x j.castSucc * x j.succ
              else x j.succ) i (z * x i.succ) := by
          ext j
          simp only [Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> first | rfl | exact absurd ‹_› (by omega) |
            (have hji : j = i := Fin.ext (by omega); subst hji; rfl)
        rw [congrArg (PiTensorProduct.tprod ℂ) (hrewrite (r • y)),
          congrArg (PiTensorProduct.tprod ℂ) (hrewrite y),
          smul_mul_assoc, (PiTensorProduct.tprod ℂ).map_update_smul]
      · by_cases hk3 : k.val = i.val + 1
        · have hrewrite (z : B) :
              (fun j : Fin (n + 1) =>
                if j.val < i.val then Function.update x k z j.castSucc
                else if j.val = i.val then
                  Function.update x k z j.castSucc * Function.update x k z j.succ
                else Function.update x k z j.succ) =
              Function.update (fun j : Fin (n + 1) =>
                if j.val < i.val then x j.castSucc
                else if j.val = i.val then x j.castSucc * x j.succ
                else x j.succ) i (x i.castSucc * z) := by
            ext j
            simp only [Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
            split_ifs <;> first | rfl | exact absurd ‹_› (by omega) |
              (have hji : j = i := Fin.ext (by omega); subst hji; rfl)
          rw [congrArg (PiTensorProduct.tprod ℂ) (hrewrite (r • y)),
            congrArg (PiTensorProduct.tprod ℂ) (hrewrite y),
            mul_smul_comm, (PiTensorProduct.tprod ℂ).map_update_smul]
        · let j₀ : Fin (n + 1) := ⟨k.val - 1, by omega⟩
          have hrewrite (z : B) :
              (fun j : Fin (n + 1) =>
                if j.val < i.val then Function.update x k z j.castSucc
                else if j.val = i.val then
                  Function.update x k z j.castSucc * Function.update x k z j.succ
                else Function.update x k z j.succ) =
              Function.update (fun j : Fin (n + 1) =>
                if j.val < i.val then x j.castSucc
                else if j.val = i.val then x j.castSucc * x j.succ
                else x j.succ) j₀ z := by
            ext j
            dsimp only [j₀]
            simp only [Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
            split_ifs <;> first | rfl | exact absurd ‹_› (by omega)
          rw [congrArg (PiTensorProduct.tprod ℂ) (hrewrite (r • y)),
            congrArg (PiTensorProduct.tprod ℂ) (hrewrite y),
            (PiTensorProduct.tprod ℂ).map_update_smul]

/-- The last cyclic face map `x₀ ⊗ ⋯ ⊗ x_{n+1} ↦ (x_{n+1} * x₀) ⊗ x₁ ⊗ ⋯ ⊗ x_n` as a
`ℂ`-multilinear map on `B^{n+2}`. -/
def hochschildLastFace (B : Type) [CommRing B] [Algebra ℂ B] (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin (n + 2) => B) (hochschildChain B n) where
  toFun x := PiTensorProduct.tprod ℂ fun j : Fin (n + 1) =>
    if j.val = 0 then x (Fin.last (n + 1)) * x 0 else x j.castSucc
  map_update_add' := by
    intro _ x k y₁ y₂
    classical
    by_cases hk0 : k.val = 0
    · have hrewrite (z : B) :
          (fun j : Fin (n + 1) =>
            if j.val = 0 then Function.update x k z (Fin.last (n + 1)) * Function.update x k z 0
            else Function.update x k z j.castSucc) =
          Function.update (fun j : Fin (n + 1) =>
            if j.val = 0 then x (Fin.last (n + 1)) * x 0 else x j.castSucc) 0
            (x (Fin.last (n + 1)) * z) := by
        ext j
        simp only [Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
          Fin.val_zero]
        split_ifs <;> first | rfl | exact absurd ‹_› (by omega)
      rw [congrArg (PiTensorProduct.tprod ℂ) (hrewrite (y₁ + y₂)),
        congrArg (PiTensorProduct.tprod ℂ) (hrewrite y₁),
        congrArg (PiTensorProduct.tprod ℂ) (hrewrite y₂),
        mul_add, (PiTensorProduct.tprod ℂ).map_update_add]
    · by_cases hkL : k.val = n + 1
      · have hrewrite (z : B) :
            (fun j : Fin (n + 1) =>
              if j.val = 0 then Function.update x k z (Fin.last (n + 1)) *
                  Function.update x k z 0
              else Function.update x k z j.castSucc) =
            Function.update (fun j : Fin (n + 1) =>
              if j.val = 0 then x (Fin.last (n + 1)) * x 0 else x j.castSucc) 0 (z * x 0) := by
          ext j
          simp only [Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
            Fin.val_zero]
          split_ifs <;> first | rfl | exact absurd ‹_› (by omega)
        rw [congrArg (PiTensorProduct.tprod ℂ) (hrewrite (y₁ + y₂)),
          congrArg (PiTensorProduct.tprod ℂ) (hrewrite y₁),
          congrArg (PiTensorProduct.tprod ℂ) (hrewrite y₂),
          add_mul, (PiTensorProduct.tprod ℂ).map_update_add]
      · let j₀ : Fin (n + 1) := ⟨k.val, by omega⟩
        have hrewrite (z : B) :
            (fun j : Fin (n + 1) =>
              if j.val = 0 then Function.update x k z (Fin.last (n + 1)) * Function.update x k z 0
              else Function.update x k z j.castSucc) =
            Function.update (fun j : Fin (n + 1) =>
              if j.val = 0 then x (Fin.last (n + 1)) * x 0 else x j.castSucc) j₀ z := by
          ext j
          dsimp only [j₀]
          simp only [Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
            Fin.val_zero]
          split_ifs <;> first | rfl | exact absurd ‹_› (by omega)
        rw [congrArg (PiTensorProduct.tprod ℂ) (hrewrite (y₁ + y₂)),
          congrArg (PiTensorProduct.tprod ℂ) (hrewrite y₁),
          congrArg (PiTensorProduct.tprod ℂ) (hrewrite y₂),
          (PiTensorProduct.tprod ℂ).map_update_add]
  map_update_smul' := by
    intro _ x k r y
    classical
    by_cases hk0 : k.val = 0
    · have hrewrite (z : B) :
          (fun j : Fin (n + 1) =>
            if j.val = 0 then Function.update x k z (Fin.last (n + 1)) * Function.update x k z 0
            else Function.update x k z j.castSucc) =
          Function.update (fun j : Fin (n + 1) =>
            if j.val = 0 then x (Fin.last (n + 1)) * x 0 else x j.castSucc) 0
            (x (Fin.last (n + 1)) * z) := by
        ext j
        simp only [Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
          Fin.val_zero]
        split_ifs <;> first | rfl | exact absurd ‹_› (by omega)
      rw [congrArg (PiTensorProduct.tprod ℂ) (hrewrite (r • y)),
        congrArg (PiTensorProduct.tprod ℂ) (hrewrite y),
        mul_smul_comm, (PiTensorProduct.tprod ℂ).map_update_smul]
    · by_cases hkL : k.val = n + 1
      · have hrewrite (z : B) :
            (fun j : Fin (n + 1) =>
              if j.val = 0 then Function.update x k z (Fin.last (n + 1)) *
                  Function.update x k z 0
              else Function.update x k z j.castSucc) =
            Function.update (fun j : Fin (n + 1) =>
              if j.val = 0 then x (Fin.last (n + 1)) * x 0 else x j.castSucc) 0 (z * x 0) := by
          ext j
          simp only [Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
            Fin.val_zero]
          split_ifs <;> first | rfl | exact absurd ‹_› (by omega)
        rw [congrArg (PiTensorProduct.tprod ℂ) (hrewrite (r • y)),
          congrArg (PiTensorProduct.tprod ℂ) (hrewrite y),
          smul_mul_assoc, (PiTensorProduct.tprod ℂ).map_update_smul]
      · let j₀ : Fin (n + 1) := ⟨k.val, by omega⟩
        have hrewrite (z : B) :
            (fun j : Fin (n + 1) =>
              if j.val = 0 then Function.update x k z (Fin.last (n + 1)) * Function.update x k z 0
              else Function.update x k z j.castSucc) =
            Function.update (fun j : Fin (n + 1) =>
              if j.val = 0 then x (Fin.last (n + 1)) * x 0 else x j.castSucc) j₀ z := by
          ext j
          dsimp only [j₀]
          simp only [Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
            Fin.val_zero]
          split_ifs <;> first | rfl | exact absurd ‹_› (by omega)
        rw [congrArg (PiTensorProduct.tprod ℂ) (hrewrite (r • y)),
          congrArg (PiTensorProduct.tprod ℂ) (hrewrite y),
          (PiTensorProduct.tprod ℂ).map_update_smul]

/-- The Hochschild boundary map `b_{n+1} : B^{⊗(n+2)} → B^{⊗(n+1)}`. -/
def hochschildBoundary (B : Type) [CommRing B] [Algebra ℂ B] (n : ℕ) :
    hochschildChain B (n + 1) →ₗ[ℂ] hochschildChain B n :=
  (∑ i : Fin (n + 1), ((-1 : ℂ) ^ (i : ℕ)) • PiTensorProduct.lift (hochschildFace B n i)) +
    ((-1 : ℂ) ^ (n + 1)) • PiTensorProduct.lift (hochschildLastFace B n)

/-- The `n`-th Hochschild homology module `HH_n(B)` over `ℂ`. -/
def HH (B : Type) [CommRing B] [Algebra ℂ B] : ℕ → Type
  | 0 => hochschildChain B 0 ⧸ LinearMap.range (hochschildBoundary B 0)
  | n + 1 =>
      LinearMap.ker (hochschildBoundary B n) ⧸
        (LinearMap.range (hochschildBoundary B (n + 1))).comap
          (LinearMap.ker (hochschildBoundary B n)).subtype

instance instAddCommGroupHH (B : Type) [CommRing B] [Algebra ℂ B] :
    (n : ℕ) → AddCommGroup (HH B n)
  | 0 => inferInstanceAs (AddCommGroup (hochschildChain B 0 ⧸ LinearMap.range (hochschildBoundary B 0)))
  | n + 1 =>
      inferInstanceAs
        (AddCommGroup
          (LinearMap.ker (hochschildBoundary B n) ⧸
            (LinearMap.range (hochschildBoundary B (n + 1))).comap
              (LinearMap.ker (hochschildBoundary B n)).subtype))

instance instModuleHH (B : Type) [CommRing B] [Algebra ℂ B] :
    (n : ℕ) → Module ℂ (HH B n)
  | 0 => inferInstanceAs (Module ℂ (hochschildChain B 0 ⧸ LinearMap.range (hochschildBoundary B 0)))
  | n + 1 =>
      inferInstanceAs
        (Module ℂ
          (LinearMap.ker (hochschildBoundary B n) ⧸
            (LinearMap.range (hochschildBoundary B (n + 1))).comap
              (LinearMap.ker (hochschildBoundary B n)).subtype))

private structure PullbackMod (A : Type) [CommRing A] (σ : A →+* A) (M : Type) where
  val : M

private instance {A : Type} [CommRing A] (σ : A →+* A) (M : Type) [AddCommGroup M] :
    AddCommGroup (PullbackMod A σ M) :=
  letI : Add (PullbackMod A σ M) := ⟨fun x y => ⟨x.val + y.val⟩⟩
  letI : Zero (PullbackMod A σ M) := ⟨⟨0⟩⟩
  letI : Neg (PullbackMod A σ M) := ⟨fun x => ⟨-x.val⟩⟩
  letI : Sub (PullbackMod A σ M) := ⟨fun x y => ⟨x.val - y.val⟩⟩
  { add_assoc := fun ⟨x⟩ ⟨y⟩ ⟨z⟩ => congrArg PullbackMod.mk (add_assoc x y z)
    zero_add := fun ⟨x⟩ => congrArg PullbackMod.mk (zero_add x)
    add_zero := fun ⟨x⟩ => congrArg PullbackMod.mk (add_zero x)
    nsmul := nsmulRec
    sub_eq_add_neg := fun ⟨x⟩ ⟨y⟩ => congrArg PullbackMod.mk (sub_eq_add_neg x y)
    zsmul := zsmulRec
    neg_add_cancel := fun ⟨x⟩ => congrArg PullbackMod.mk (neg_add_cancel x)
    add_comm := fun ⟨x⟩ ⟨y⟩ => congrArg PullbackMod.mk (add_comm x y) }

private instance {A : Type} [CommRing A] (σ : A →+* A) (M : Type)
    [AddCommGroup M] [Module A M] : Module A (PullbackMod A σ M) where
  smul a x := ⟨σ a • x.val⟩
  one_smul := fun ⟨x⟩ => congrArg PullbackMod.mk (by rw [map_one, one_smul])
  mul_smul a b := fun ⟨x⟩ => by
    change PullbackMod.mk (σ (a * b) • x) = PullbackMod.mk (σ a • (σ b • x))
    rw [map_mul, mul_smul]
  smul_zero a := congrArg PullbackMod.mk (smul_zero (σ a))
  smul_add a := fun ⟨x⟩ ⟨y⟩ => congrArg PullbackMod.mk (smul_add (σ a) x y)
  add_smul a b := fun ⟨x⟩ => by
    change PullbackMod.mk (σ (a + b) • x) = PullbackMod.mk (σ a • x + σ b • x)
    rw [map_add, add_smul]
  zero_smul := fun ⟨x⟩ => congrArg PullbackMod.mk (by rw [map_zero, zero_smul])

/-- The `ℂ`-linear action of `g : G` on Kähler `n`-forms `⋀[A]^n Ω[A⁄ℂ]`. -/
def formAction (G A : Type) [Group G] [CommRing A] [Algebra ℂ A]
    [MulSemiringAction G A] [SMulCommClass G ℂ A] (n : ℕ) (g : G) :
    RestrictScalars ℂ A (⋀[A]^n Ω[A⁄ℂ]) →ₗ[ℂ] RestrictScalars ℂ A (⋀[A]^n Ω[A⁄ℂ]) := by
  let σ : A →ₐ[ℂ] A :=
    { toFun := fun a => g • a
      map_one' := smul_one g
      map_mul' := fun a b => smul_mul' g a b
      map_zero' := smul_zero g
      map_add' := fun a b => smul_add g a b
      commutes' := fun c => by rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one] }
  letI : Module ℂ (PullbackMod A σ.toRingHom Ω[A⁄ℂ]) :=
    { smul := fun c x => ⟨c • x.val⟩
      one_smul := fun ⟨x⟩ => congrArg PullbackMod.mk (one_smul ℂ x)
      mul_smul := fun c₁ c₂ ⟨x⟩ => congrArg PullbackMod.mk (mul_smul c₁ c₂ x)
      smul_zero := fun c => congrArg PullbackMod.mk (smul_zero c)
      smul_add := fun c ⟨x⟩ ⟨y⟩ => congrArg PullbackMod.mk (smul_add c x y)
      add_smul := fun c₁ c₂ ⟨x⟩ => congrArg PullbackMod.mk (add_smul c₁ c₂ x)
      zero_smul := fun ⟨x⟩ => congrArg PullbackMod.mk (zero_smul ℂ x) }
  letI : IsScalarTower ℂ A (PullbackMod A σ.toRingHom Ω[A⁄ℂ]) :=
    { smul_assoc := fun c a ⟨x⟩ => congrArg PullbackMod.mk
        (by
          have hs : σ (c • a) = c • σ a := map_smul σ c a
          change σ (c • a) • x = c • (σ a • x)
          rw [hs, smul_assoc]) }
  let dg_der : Derivation ℂ A (PullbackMod A σ.toRingHom Ω[A⁄ℂ]) :=
    { toFun := fun a => ⟨KaehlerDifferential.D ℂ A (σ a)⟩
      map_add' := fun a b => congrArg PullbackMod.mk (by rw [map_add, map_add])
      map_smul' := fun c a => congrArg PullbackMod.mk
        (by
          have hs : σ (c • a) = c • σ a := map_smul σ c a
          change KaehlerDifferential.D ℂ A (σ (c • a)) = c • KaehlerDifferential.D ℂ A (σ a)
          rw [hs, Derivation.map_smul])
      map_one_eq_zero' := by
        change PullbackMod.mk (KaehlerDifferential.D ℂ A (σ 1)) = PullbackMod.mk 0
        rw [map_one σ, Derivation.map_one_eq_zero]
      leibniz' := fun a b => congrArg PullbackMod.mk
        (by
          change KaehlerDifferential.D ℂ A (σ (a * b)) =
            σ a • KaehlerDifferential.D ℂ A (σ b) + σ b • KaehlerDifferential.D ℂ A (σ a)
          rw [map_mul, Derivation.leibniz]) }
  let dg : Ω[A⁄ℂ] →ₗ[A] PullbackMod A σ.toRingHom Ω[A⁄ℂ] :=
    dg_der.liftKaehlerDifferential
  let alt : Ω[A⁄ℂ] [⋀^Fin n]→ₗ[A] PullbackMod A σ.toRingHom (⋀[A]^n Ω[A⁄ℂ]) :=
    { toFun := fun ω => ⟨exteriorPower.ιMulti A n (fun i => (dg (ω i)).val)⟩
      map_update_add' := fun x i y₁ y₂ => by
        classical
        apply congrArg PullbackMod.mk
        have h : (fun j => (dg (Function.update x i (y₁ + y₂) j)).val) =
            Function.update (fun j => (dg (x j)).val) i ((dg y₁).val + (dg y₂).val) := by
          ext j
          by_cases hj : j = i
          · subst hj; rw [Function.update_self, Function.update_self, dg.map_add]; rfl
          · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        have h1 : (fun j => (dg (Function.update x i y₁ j)).val) =
            Function.update (fun j => (dg (x j)).val) i (dg y₁).val := by
          ext j
          by_cases hj : j = i
          · subst hj; rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        have h2 : (fun j => (dg (Function.update x i y₂ j)).val) =
            Function.update (fun j => (dg (x j)).val) i (dg y₂).val := by
          ext j
          by_cases hj : j = i
          · subst hj; rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        rw [h, h1, h2, (exteriorPower.ιMulti A n).map_update_add]
      map_update_smul' := fun x i r y => by
        classical
        apply congrArg PullbackMod.mk
        have h : (fun j => (dg (Function.update x i (r • y) j)).val) =
            Function.update (fun j => (dg (x j)).val) i (σ r • (dg y).val) := by
          ext j
          by_cases hj : j = i
          · subst hj; rw [Function.update_self, Function.update_self, dg.map_smul]; rfl
          · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        have h1 : (fun j => (dg (Function.update x i y j)).val) =
            Function.update (fun j => (dg (x j)).val) i (dg y).val := by
          ext j
          by_cases hj : j = i
          · subst hj; rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        rw [h, h1, (exteriorPower.ιMulti A n).map_update_smul]
        rfl
      map_eq_zero_of_eq' := fun ω i j hij hne => by
        change PullbackMod.mk _ = PullbackMod.mk 0
        exact congrArg PullbackMod.mk
          ((exteriorPower.ιMulti A n).map_eq_zero_of_eq _ (congrArg (fun x => (dg x).val) hij) hne) }
  let fn : ⋀[A]^n Ω[A⁄ℂ] →ₗ[A] PullbackMod A σ.toRingHom (⋀[A]^n Ω[A⁄ℂ]) :=
    exteriorPower.alternatingMapLinearEquiv alt
  exact
    { toFun := fun ω => (RestrictScalars.addEquiv ℂ A _).symm (fn (RestrictScalars.addEquiv ℂ A _ ω)).val
      map_add' := fun x y => by
        rw [(RestrictScalars.addEquiv ℂ A _).map_add, fn.map_add]
        exact (RestrictScalars.addEquiv ℂ A _).symm.map_add _ _
      map_smul' := fun c x => by
        have hc : σ (algebraMap ℂ A c) = algebraMap ℂ A c := σ.commutes c
        have hsm := fn.map_smul (algebraMap ℂ A c) (RestrictScalars.addEquiv ℂ A _ x)
        have h1 : (fn (algebraMap ℂ A c • RestrictScalars.addEquiv ℂ A _ x)).val =
            σ (algebraMap ℂ A c) • (fn (RestrictScalars.addEquiv ℂ A _ x)).val :=
          congrArg PullbackMod.val hsm
        rw [hc] at h1
        exact congrArg (RestrictScalars.addEquiv ℂ A _).symm h1 }

/-- The `ℂ`-submodule of `G`-invariant Kähler `n`-forms `(Ω^n_{A/ℂ})^G`. -/
def invariantForms (G A : Type) [Group G] [CommRing A] [Algebra ℂ A]
    [MulSemiringAction G A] [SMulCommClass G ℂ A] (n : ℕ) :
    Submodule ℂ (RestrictScalars ℂ A (⋀[A]^n Ω[A⁄ℂ])) where
  carrier := {ω | ∀ g : G, formAction G A n g ω = ω}
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g]
  zero_mem' g := map_zero _
  smul_mem' c {x} hx g := by rw [map_smul, hx g]

/-- Reference: https://mathoverflow.net/questions/509933/hochschild-homology-of-ring-of-invariants
If `A` is a smooth `ℂ`-algebra with an action of a finite group `G`, is the Hochschild homology
`HH_n(A^G)` `ℂ`-linearly isomorphic to the `G`-invariant differential `n`-forms `(Ω^n_{A/ℂ})^G`? -/
theorem main :
    ∀ (G : Type) [Group G] [Finite G]
      (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
      [MulSemiringAction G A] [SMulCommClass G ℂ A],
      ∀ n : ℕ, Nonempty (HH (invariantSubalgebra G A) n ≃ₗ[ℂ] invariantForms G A n) := by
  sorry

end

end OMA.S_mo_509933
