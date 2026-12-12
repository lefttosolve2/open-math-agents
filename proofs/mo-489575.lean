import OMAStatements.S_mo_489575

/-!
# Proof of MO-489575: Lie Algebroids and Leibniz Algebroids

Complete proof of `OMA.S_mo_489575.main` establishing:
1. Functorial Liezation `M ⧸ leibnizKernel L` of any Leibniz algebroid `L` over `(R, A)`
   together with its universal property as left adjoint to the inclusion of Lie algebroids.
2. Anchor vanishing on `leibnizKernel L`.
3. Automatic properties of any Lie algebroid (trivial Leibniz kernel, skew-symmetry, and
   left-slot `A`-Leibniz rule).
4. Recovery of the classical Leibniz algebra quotient when `A = R`.
5. Explicit counterexample over `R = ℤ`, `A = ℤ × ℤ` showing that `a • [x, x]` need not lie
   in the `ℤ`-span of squares nor in the left center.
-/

namespace OMA.P_mo_489575

open OMA.S_mo_489575

section Helpers

variable {R A M : Type} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

private theorem leibnizKernel_le (L : LeibnizAlgebroid R A M) (I : Submodule A M)
    (h1 : ∀ x : M, L.bracket x x ∈ I)
    (h2 : ∀ u ∈ I, ∀ y : M, L.bracket u y ∈ I)
    (h3 : ∀ y : M, ∀ u ∈ I, L.bracket y u ∈ I) :
    leibnizKernel L ≤ I :=
  sInf_le ⟨h1, h2, h3⟩

private theorem bracket_self_mem_leibnizKernel (L : LeibnizAlgebroid R A M) (x : M) :
    L.bracket x x ∈ leibnizKernel L :=
  Submodule.mem_sInf.mpr fun _ hI => hI.1 x

private theorem bracket_left_mem_leibnizKernel (L : LeibnizAlgebroid R A M)
    {u : M} (hu : u ∈ leibnizKernel L) (y : M) :
    L.bracket u y ∈ leibnizKernel L :=
  Submodule.mem_sInf.mpr fun I hI => hI.2.1 u (Submodule.mem_sInf.mp hu I hI) y

private theorem bracket_right_mem_leibnizKernel (L : LeibnizAlgebroid R A M)
    (y : M) {u : M} (hu : u ∈ leibnizKernel L) :
    L.bracket y u ∈ leibnizKernel L :=
  Submodule.mem_sInf.mpr fun I hI => hI.2.2 y u (Submodule.mem_sInf.mp hu I hI)

private theorem anchor_eq_zero_of_mem_leibnizKernel (L : LeibnizAlgebroid R A M)
    {u : M} (hu : u ∈ leibnizKernel L) :
    L.anchor u = 0 := by
  have hle : leibnizKernel L ≤ LinearMap.ker L.anchor := by
    apply leibnizKernel_le
    · intro x
      rw [LinearMap.mem_ker]
      ext a
      simp [L.anchor_bracket]
    · intro v hv y
      rw [LinearMap.mem_ker] at hv ⊢
      ext a
      simp [L.anchor_bracket, hv]
    · intro y v hv
      rw [LinearMap.mem_ker] at hv ⊢
      ext a
      simp [L.anchor_bracket, hv]
  exact LinearMap.mem_ker.mp (hle hu)

private def quotientBracketFun (L : LeibnizAlgebroid R A M) :
    (M ⧸ leibnizKernel L) → (M ⧸ leibnizKernel L) → (M ⧸ leibnizKernel L) :=
  Quotient.lift₂ (fun x y : M => (leibnizKernel L).mkQ (L.bracket x y)) (by
    intro x₁ y₁ x₂ y₂ hx hy
    have hx' : x₁ - x₂ ∈ leibnizKernel L :=
      (Submodule.Quotient.eq (leibnizKernel L)).mp (Quotient.sound hx)
    have hy' : y₁ - y₂ ∈ leibnizKernel L :=
      (Submodule.Quotient.eq (leibnizKernel L)).mp (Quotient.sound hy)
    change Submodule.Quotient.mk (L.bracket x₁ y₁) = Submodule.Quotient.mk (L.bracket x₂ y₂)
    rw [Submodule.Quotient.eq]
    have hdiff : L.bracket x₁ y₁ - L.bracket x₂ y₂ =
        L.bracket (x₁ - x₂) y₁ + L.bracket x₂ (y₁ - y₂) := by
      simp only [map_sub, LinearMap.sub_apply]
      rw [sub_add_sub_cancel]
    rw [hdiff]
    exact (leibnizKernel L).add_mem
      (bracket_left_mem_leibnizKernel L hx' y₁)
      (bracket_right_mem_leibnizKernel L x₂ hy'))

private def quotientBracket (L : LeibnizAlgebroid R A M) :
    (M ⧸ leibnizKernel L) →ₗ[R] (M ⧸ leibnizKernel L) →ₗ[R] (M ⧸ leibnizKernel L) :=
  { toFun := fun q₁ =>
      { toFun := fun q₂ => quotientBracketFun L q₁ q₂
        map_add' := fun q₂ q₃ => by
          induction q₁ using Submodule.Quotient.induction_on with
          | _ x =>
            induction q₂ using Submodule.Quotient.induction_on with
            | _ y =>
              induction q₃ using Submodule.Quotient.induction_on with
              | _ z =>
                change (leibnizKernel L).mkQ (L.bracket x (y + z)) =
                  (leibnizKernel L).mkQ (L.bracket x y) + (leibnizKernel L).mkQ (L.bracket x z)
                rw [map_add, map_add]
        map_smul' := fun r q₂ => by
          induction q₁ using Submodule.Quotient.induction_on with
          | _ x =>
            induction q₂ using Submodule.Quotient.induction_on with
            | _ y =>
              change (leibnizKernel L).mkQ (L.bracket x (r • y)) =
                r • (leibnizKernel L).mkQ (L.bracket x y)
              rw [map_smul, ← algebraMap_smul A r, map_smul, algebraMap_smul] }
    map_add' := fun q₁ q₂ => LinearMap.ext fun q₃ => by
      induction q₁ using Submodule.Quotient.induction_on with
      | _ x₁ =>
        induction q₂ using Submodule.Quotient.induction_on with
        | _ x₂ =>
          induction q₃ using Submodule.Quotient.induction_on with
          | _ y =>
            change (leibnizKernel L).mkQ (L.bracket (x₁ + x₂) y) =
              (leibnizKernel L).mkQ (L.bracket x₁ y) + (leibnizKernel L).mkQ (L.bracket x₂ y)
            rw [map_add, LinearMap.add_apply, map_add]
    map_smul' := fun r q₁ => LinearMap.ext fun q₂ => by
      induction q₁ using Submodule.Quotient.induction_on with
      | _ x =>
        induction q₂ using Submodule.Quotient.induction_on with
        | _ y =>
          change (leibnizKernel L).mkQ (L.bracket (r • x) y) =
            r • (leibnizKernel L).mkQ (L.bracket x y)
          rw [map_smul, LinearMap.smul_apply, ← algebraMap_smul A r, map_smul, algebraMap_smul] }

private def quotientAnchor (L : LeibnizAlgebroid R A M) :
    (M ⧸ leibnizKernel L) →ₗ[A] (A →ₗ[R] A) :=
  (leibnizKernel L).liftQ L.anchor (fun _ hu =>
    LinearMap.mem_ker.mpr (anchor_eq_zero_of_mem_leibnizKernel L hu))

private def liezation (L : LeibnizAlgebroid R A M) :
    LieAlgebroid R A (M ⧸ leibnizKernel L) where
  bracket := quotientBracket L
  leibniz := fun q₁ q₂ q₃ => by
    induction q₁ using Submodule.Quotient.induction_on with
    | _ x =>
      induction q₂ using Submodule.Quotient.induction_on with
      | _ y =>
        induction q₃ using Submodule.Quotient.induction_on with
        | _ z =>
          change (leibnizKernel L).mkQ (L.bracket x (L.bracket y z)) =
            (leibnizKernel L).mkQ (L.bracket (L.bracket x y) z) +
              (leibnizKernel L).mkQ (L.bracket y (L.bracket x z))
          rw [← map_add, L.leibniz]
  anchor := quotientAnchor L
  anchor_deriv := fun q a b => by
    induction q using Submodule.Quotient.induction_on with
    | _ x => exact L.anchor_deriv x a b
  anchor_bracket := fun q₁ q₂ a => by
    induction q₁ using Submodule.Quotient.induction_on with
    | _ x =>
      induction q₂ using Submodule.Quotient.induction_on with
      | _ y => exact L.anchor_bracket x y a
  bracket_smul_right := fun q₁ q₂ a => by
    induction q₁ using Submodule.Quotient.induction_on with
    | _ x =>
      induction q₂ using Submodule.Quotient.induction_on with
      | _ y =>
        change (leibnizKernel L).mkQ (L.bracket x (a • y)) =
          a • (leibnizKernel L).mkQ (L.bracket x y) +
            (L.anchor x a) • (leibnizKernel L).mkQ y
        rw [L.bracket_smul_right, map_add, map_smul, map_smul]
  alt := fun q => by
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      change (leibnizKernel L).mkQ (L.bracket x x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact bracket_self_mem_leibnizKernel L x

private def liezationProj (L : LeibnizAlgebroid R A M) :
    LeibnizAlgebroidHom L (liezation L).toLeibnizAlgebroid where
  toLinearMap := (leibnizKernel L).mkQ
  map_bracket := fun _ _ => rfl
  map_anchor := fun _ => rfl

private theorem part1 (L : LeibnizAlgebroid R A M) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module A Q)
      (_ : IsScalarTower R A Q) (L_Lie : LieAlgebroid R A Q)
      (π : LeibnizAlgebroidHom L L_Lie.toLeibnizAlgebroid),
      Function.Surjective π.toLinearMap ∧
      LinearMap.ker π.toLinearMap = leibnizKernel L ∧
      ∀ (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
        (L' : LieAlgebroid R A N) (φ : LeibnizAlgebroidHom L L'.toLeibnizAlgebroid),
        ∃! ψ : LeibnizAlgebroidHom L_Lie.toLeibnizAlgebroid L'.toLeibnizAlgebroid,
          ∀ x : M, ψ.toLinearMap (π.toLinearMap x) = φ.toLinearMap x := by
  refine ⟨M ⧸ leibnizKernel L, inferInstance, inferInstance, inferInstance, inferInstance,
    liezation L, liezationProj L,
    Submodule.mkQ_surjective (leibnizKernel L),
    Submodule.ker_mkQ (leibnizKernel L), ?_⟩
  intro N _ _ _ _ L' φ
  have hker : leibnizKernel L ≤ LinearMap.ker φ.toLinearMap := by
    apply leibnizKernel_le
    · intro x
      rw [LinearMap.mem_ker, φ.map_bracket, L'.alt]
    · intro u hu y
      rw [LinearMap.mem_ker] at hu ⊢
      rw [φ.map_bracket, hu, map_zero, LinearMap.zero_apply]
    · intro y u hu
      rw [LinearMap.mem_ker] at hu ⊢
      rw [φ.map_bracket, hu, map_zero]
  let ψ : LeibnizAlgebroidHom (liezation L).toLeibnizAlgebroid L'.toLeibnizAlgebroid :=
    { toLinearMap := (leibnizKernel L).liftQ φ.toLinearMap hker
      map_bracket := fun q₁ q₂ => by
        induction q₁ using Submodule.Quotient.induction_on with
        | _ x =>
          induction q₂ using Submodule.Quotient.induction_on with
          | _ y => exact φ.map_bracket x y
      map_anchor := fun q => by
        induction q using Submodule.Quotient.induction_on with
        | _ x => exact φ.map_anchor x }
  refine ⟨ψ, fun _ => rfl, ?_⟩
  intro ψ' hψ'
  cases ψ' with
  | mk f hf_b hf_a =>
    congr 1
    ext x
    exact hψ' x

private theorem part3 (L' : LieAlgebroid R A M) :
    leibnizKernel L'.toLeibnizAlgebroid = ⊥ ∧
    (∀ x y : M, L'.bracket x y = -L'.bracket y x) ∧
    (∀ (a : A) (x y : M),
      L'.bracket (a • x) y = a • L'.bracket x y - (L'.anchor y a) • x) := by
  have hker : leibnizKernel L'.toLeibnizAlgebroid = ⊥ := by
    rw [eq_bot_iff]
    apply leibnizKernel_le
    · intro x
      rw [Submodule.mem_bot]
      exact L'.alt x
    · intro u hu y
      rw [Submodule.mem_bot] at hu ⊢
      rw [hu, map_zero, LinearMap.zero_apply]
    · intro y u hu
      rw [Submodule.mem_bot] at hu ⊢
      rw [hu, map_zero]
  have hskew : ∀ x y : M, L'.bracket x y = -L'.bracket y x := by
    intro x y
    have h := L'.alt (x + y)
    simp only [map_add, LinearMap.add_apply, L'.alt, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  refine ⟨hker, hskew, ?_⟩
  intro a x y
  rw [hskew (a • x) y, L'.bracket_smul_right, neg_add, ← smul_neg, ← hskew x y, sub_eq_add_neg]

end Helpers

section ClassicalCase

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

private theorem part4 (L : LeibnizAlgebroid R R M) :
    leibnizKernel L = Submodule.span R (Set.range fun x : M => L.bracket x x) ∧
    ∀ u ∈ leibnizKernel L, ∀ y : M, L.bracket u y = 0 := by
  let J : Submodule R M := Submodule.span R (Set.range fun x : M => L.bracket x x)
  have hleft_zero : ∀ u ∈ J, ∀ y : M, L.bracket u y = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨x, rfl⟩
      intro y
      have h := L.leibniz x x y
      have hsub := congrArg (fun t => t - L.bracket x (L.bracket x y)) h.symm
      simpa using hsub
    | zero =>
      intro y
      rw [map_zero, LinearMap.zero_apply]
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      intro y
      rw [map_add, LinearMap.add_apply, ih₁ y, ih₂ y, add_zero]
    | smul r u _ ih =>
      intro y
      rw [map_smul, LinearMap.smul_apply, ih y, smul_zero]
  have hright_mem : ∀ y : M, ∀ u ∈ J, L.bracket y u ∈ J := by
    intro y u hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨x, rfl⟩
      have h1 := L.leibniz y x x
      have h2 : L.bracket (x + L.bracket y x) (x + L.bracket y x) =
          L.bracket x x + (L.bracket (L.bracket y x) x + L.bracket x (L.bracket y x)) +
            L.bracket (L.bracket y x) (L.bracket y x) := by
        simp only [map_add, LinearMap.add_apply]
        rw [add_assoc (L.bracket x x),
          ← add_assoc (L.bracket (L.bracket y x) x),
          ← add_assoc (L.bracket x x)]
      have heq : L.bracket y (L.bracket x x) =
          L.bracket (x + L.bracket y x) (x + L.bracket y x) -
            L.bracket x x - L.bracket (L.bracket y x) (L.bracket y x) := by
        rw [h2, ← h1, add_sub_right_comm, add_sub_cancel_left, add_sub_cancel_right]
      rw [heq]
      exact J.sub_mem (J.sub_mem (Submodule.subset_span ⟨x + L.bracket y x, rfl⟩)
        (Submodule.subset_span ⟨x, rfl⟩)) (Submodule.subset_span ⟨L.bracket y x, rfl⟩)
    | zero =>
      rw [map_zero]
      exact J.zero_mem
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      rw [map_add]
      exact J.add_mem ih₁ ih₂
    | smul r u _ ih =>
      rw [map_smul]
      exact J.smul_mem r ih
  have heq : leibnizKernel L = J := by
    apply le_antisymm
    · apply leibnizKernel_le
      · intro x
        exact Submodule.subset_span ⟨x, rfl⟩
      · intro u hu y
        rw [hleft_zero u hu y]
        exact J.zero_mem
      · exact hright_mem
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact bracket_self_mem_leibnizKernel L x
  exact ⟨heq, fun u hu => hleft_zero u (heq ▸ hu)⟩

end ClassicalCase

section Witness

private structure WitnessMod where
  a1 : ℤ
  a2 : ℤ
  b1 : ℤ
  b2 : ℤ

private theorem WitnessMod.ext {x y : WitnessMod}
    (h1 : x.a1 = y.a1) (h2 : x.a2 = y.a2) (h3 : x.b1 = y.b1) (h4 : x.b2 = y.b2) :
    x = y := by
  cases x; cases y; congr

private instance : AddCommGroup WitnessMod where
  add x y := ⟨x.a1 + y.a1, x.a2 + y.a2, x.b1 + y.b1, x.b2 + y.b2⟩
  zero := ⟨0, 0, 0, 0⟩
  neg x := ⟨-x.a1, -x.a2, -x.b1, -x.b2⟩
  sub x y := ⟨x.a1 - y.a1, x.a2 - y.a2, x.b1 - y.b1, x.b2 - y.b2⟩
  nsmul n x := ⟨n * x.a1, n * x.a2, n * x.b1, n * x.b2⟩
  zsmul n x := ⟨n * x.a1, n * x.a2, n * x.b1, n * x.b2⟩
  add_assoc _ _ _ := WitnessMod.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := WitnessMod.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := WitnessMod.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := WitnessMod.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := WitnessMod.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := WitnessMod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero x := WitnessMod.ext
    (by change ((0 : ℕ) : ℤ) * x.a1 = 0; ring)
    (by change ((0 : ℕ) : ℤ) * x.a2 = 0; ring)
    (by change ((0 : ℕ) : ℤ) * x.b1 = 0; ring)
    (by change ((0 : ℕ) : ℤ) * x.b2 = 0; ring)
  nsmul_succ n x := WitnessMod.ext
    (by change ((n + 1 : ℕ) : ℤ) * x.a1 = (n : ℤ) * x.a1 + x.a1; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℤ) * x.a2 = (n : ℤ) * x.a2 + x.a2; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℤ) * x.b1 = (n : ℤ) * x.b1 + x.b1; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℤ) * x.b2 = (n : ℤ) * x.b2 + x.b2; push_cast; ring)
  zsmul_zero' x := WitnessMod.ext
    (by change (0 : ℤ) * x.a1 = 0; ring)
    (by change (0 : ℤ) * x.a2 = 0; ring)
    (by change (0 : ℤ) * x.b1 = 0; ring)
    (by change (0 : ℤ) * x.b2 = 0; ring)
  zsmul_succ' n x := WitnessMod.ext
    (by change ((n + 1 : ℕ) : ℤ) * x.a1 = (n : ℤ) * x.a1 + x.a1; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℤ) * x.a2 = (n : ℤ) * x.a2 + x.a2; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℤ) * x.b1 = (n : ℤ) * x.b1 + x.b1; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℤ) * x.b2 = (n : ℤ) * x.b2 + x.b2; push_cast; ring)
  zsmul_neg' n x := WitnessMod.ext
    (by change Int.negSucc n * x.a1 = -(((n + 1 : ℕ) : ℤ) * x.a1); rw [Int.negSucc_eq]; push_cast; ring)
    (by change Int.negSucc n * x.a2 = -(((n + 1 : ℕ) : ℤ) * x.a2); rw [Int.negSucc_eq]; push_cast; ring)
    (by change Int.negSucc n * x.b1 = -(((n + 1 : ℕ) : ℤ) * x.b1); rw [Int.negSucc_eq]; push_cast; ring)
    (by change Int.negSucc n * x.b2 = -(((n + 1 : ℕ) : ℤ) * x.b2); rw [Int.negSucc_eq]; push_cast; ring)

private instance : Module (ℤ × ℤ) WitnessMod where
  smul a x := ⟨a.1 * x.a1, a.1 * x.a2, a.2 * x.b1, a.2 * x.b2⟩
  one_smul _ := WitnessMod.ext (one_mul _) (one_mul _) (one_mul _) (one_mul _)
  mul_smul _ _ _ := WitnessMod.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := WitnessMod.ext (mul_zero _) (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add _ _ _ := WitnessMod.ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := WitnessMod.ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := WitnessMod.ext (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _)

private def wBracketFun (x y : WitnessMod) : WitnessMod :=
  ⟨0, (x.a1 + x.b1) * y.a2 - y.a1 * (x.a2 + x.b2),
   0, (x.a1 + x.b1) * y.b2 - y.b1 * (x.a2 + x.b2)⟩

private def wBracket : WitnessMod →ₗ[ℤ] WitnessMod →ₗ[ℤ] WitnessMod :=
  { toFun := fun x =>
      { toFun := fun y => wBracketFun x y
        map_add' := fun y₁ y₂ => WitnessMod.ext
          (by change (0 : ℤ) = 0 + 0; rfl)
          (by change (x.a1 + x.b1) * (y₁.a2 + y₂.a2) - (y₁.a1 + y₂.a1) * (x.a2 + x.b2) =
                ((x.a1 + x.b1) * y₁.a2 - y₁.a1 * (x.a2 + x.b2)) +
                ((x.a1 + x.b1) * y₂.a2 - y₂.a1 * (x.a2 + x.b2)); ring)
          (by change (0 : ℤ) = 0 + 0; rfl)
          (by change (x.a1 + x.b1) * (y₁.b2 + y₂.b2) - (y₁.b1 + y₂.b1) * (x.a2 + x.b2) =
                ((x.a1 + x.b1) * y₁.b2 - y₁.b1 * (x.a2 + x.b2)) +
                ((x.a1 + x.b1) * y₂.b2 - y₂.b1 * (x.a2 + x.b2)); ring)
        map_smul' := fun r y => WitnessMod.ext
          (by change (0 : ℤ) = r * 0; ring)
          (by change (x.a1 + x.b1) * (r * y.a2) - (r * y.a1) * (x.a2 + x.b2) =
                r * ((x.a1 + x.b1) * y.a2 - y.a1 * (x.a2 + x.b2)); ring)
          (by change (0 : ℤ) = r * 0; ring)
          (by change (x.a1 + x.b1) * (r * y.b2) - (r * y.b1) * (x.a2 + x.b2) =
                r * ((x.a1 + x.b1) * y.b2 - y.b1 * (x.a2 + x.b2)); ring) }
    map_add' := fun x₁ x₂ => LinearMap.ext fun y => WitnessMod.ext
      (by change (0 : ℤ) = 0 + 0; rfl)
      (by change ((x₁.a1 + x₂.a1) + (x₁.b1 + x₂.b1)) * y.a2 -
              y.a1 * ((x₁.a2 + x₂.a2) + (x₁.b2 + x₂.b2)) =
            ((x₁.a1 + x₁.b1) * y.a2 - y.a1 * (x₁.a2 + x₁.b2)) +
            ((x₂.a1 + x₂.b1) * y.a2 - y.a1 * (x₂.a2 + x₂.b2)); ring)
      (by change (0 : ℤ) = 0 + 0; rfl)
      (by change ((x₁.a1 + x₂.a1) + (x₁.b1 + x₂.b1)) * y.b2 -
              y.b1 * ((x₁.a2 + x₂.a2) + (x₁.b2 + x₂.b2)) =
            ((x₁.a1 + x₁.b1) * y.b2 - y.b1 * (x₁.a2 + x₁.b2)) +
            ((x₂.a1 + x₂.b1) * y.b2 - y.b1 * (x₂.a2 + x₂.b2)); ring)
    map_smul' := fun r x => LinearMap.ext fun y => WitnessMod.ext
      (by change (0 : ℤ) = r * 0; ring)
      (by change (r * x.a1 + r * x.b1) * y.a2 - y.a1 * (r * x.a2 + r * x.b2) =
            r * ((x.a1 + x.b1) * y.a2 - y.a1 * (x.a2 + x.b2)); ring)
      (by change (0 : ℤ) = r * 0; ring)
      (by change (r * x.a1 + r * x.b1) * y.b2 - y.b1 * (r * x.a2 + r * x.b2) =
            r * ((x.a1 + x.b1) * y.b2 - y.b1 * (x.a2 + x.b2)); ring) }

private def witnessAlgebroid : LeibnizAlgebroid ℤ (ℤ × ℤ) WitnessMod where
  bracket := wBracket
  leibniz := fun x y z => WitnessMod.ext
    (by change (0 : ℤ) = 0 + 0; rfl)
    (by change (x.a1 + x.b1) * ((y.a1 + y.b1) * z.a2 - z.a1 * (y.a2 + y.b2)) -
            0 * (x.a2 + x.b2) =
          ((0 + 0) * z.a2 - z.a1 * (((x.a1 + x.b1) * y.a2 - y.a1 * (x.a2 + x.b2)) +
            ((x.a1 + x.b1) * y.b2 - y.b1 * (x.a2 + x.b2)))) +
          ((y.a1 + y.b1) * ((x.a1 + x.b1) * z.a2 - z.a1 * (x.a2 + x.b2)) -
            0 * (y.a2 + y.b2)); ring)
    (by change (0 : ℤ) = 0 + 0; rfl)
    (by change (x.a1 + x.b1) * ((y.a1 + y.b1) * z.b2 - z.b1 * (y.a2 + y.b2)) -
            0 * (x.a2 + x.b2) =
          ((0 + 0) * z.b2 - z.b1 * (((x.a1 + x.b1) * y.a2 - y.a1 * (x.a2 + x.b2)) +
            ((x.a1 + x.b1) * y.b2 - y.b1 * (x.a2 + x.b2)))) +
          ((y.a1 + y.b1) * ((x.a1 + x.b1) * z.b2 - z.b1 * (x.a2 + x.b2)) -
            0 * (y.a2 + y.b2)); ring)
  anchor := 0
  anchor_deriv := fun _ _ _ => by simp
  anchor_bracket := fun _ _ _ => by simp
  bracket_smul_right := fun x y a => WitnessMod.ext
    (by change (0 : ℤ) = a.1 * 0 + 0 * y.a1; ring)
    (by change (x.a1 + x.b1) * (a.1 * y.a2) - (a.1 * y.a1) * (x.a2 + x.b2) =
          a.1 * ((x.a1 + x.b1) * y.a2 - y.a1 * (x.a2 + x.b2)) + 0 * y.a2; ring)
    (by change (0 : ℤ) = a.2 * 0 + 0 * y.b1; ring)
    (by change (x.a1 + x.b1) * (a.2 * y.b2) - (a.2 * y.b1) * (x.a2 + x.b2) =
          a.2 * ((x.a1 + x.b1) * y.b2 - y.b1 * (x.a2 + x.b2)) + 0 * y.b2; ring)

private theorem part5 :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (ℤ × ℤ) M)
      (L : LeibnizAlgebroid ℤ (ℤ × ℤ) M) (x y : M) (a : ℤ × ℤ),
      a • L.bracket x x ∉ Submodule.span ℤ (Set.range fun u : M => L.bracket u u) ∧
      L.bracket (a • L.bracket x x) y ≠ 0 := by
  let x : WitnessMod := ⟨1, 0, 0, 1⟩
  let y : WitnessMod := ⟨1, 0, 0, 0⟩
  let a : ℤ × ℤ := (1, 0)
  refine ⟨WitnessMod, inferInstance, inferInstance, witnessAlgebroid, x, y, a, ?_, ?_⟩
  · intro hmem
    have hsum : ∀ v ∈ Submodule.span ℤ
        (Set.range fun u : WitnessMod => witnessAlgebroid.bracket u u),
        v.a2 + v.b2 = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨u, rfl⟩
        change ((u.a1 + u.b1) * u.a2 - u.a1 * (u.a2 + u.b2)) +
          ((u.a1 + u.b1) * u.b2 - u.b1 * (u.a2 + u.b2)) = 0
        ring
      | zero => rfl
      | add v₁ v₂ _ _ ih₁ ih₂ =>
        change (v₁.a2 + v₂.a2) + (v₁.b2 + v₂.b2) = 0
        omega
      | smul r v _ ih =>
        change r * v.a2 + r * v.b2 = 0
        calc r * v.a2 + r * v.b2 = r * (v.a2 + v.b2) := by ring
          _ = r * 0 := by rw [ih]
          _ = 0 := by ring
    have hval := hsum (a • witnessAlgebroid.bracket x x) hmem
    change (1 : ℤ) * ((1 + 0) * 0 - 1 * (0 + 1)) + 0 * ((1 + 0) * 1 - 0 * (0 + 1)) = 0 at hval
    omega
  · intro hzero
    have hcoord := congrArg WitnessMod.a2 hzero
    change ((1 * 0 + 0 * 0) * 0 - 1 * (1 * ((1 + 0) * 0 - 1 * (0 + 1)) +
      0 * ((1 + 0) * 1 - 0 * (0 + 1)))) = 0 at hcoord
    omega

end Witness

theorem main_proof :
    (∀ (R A M : Type) [CommRing R] [CommRing A] [Algebra R A]
        [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
        (L : LeibnizAlgebroid R A M),
      ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module A Q)
        (_ : IsScalarTower R A Q) (L_Lie : LieAlgebroid R A Q)
        (π : LeibnizAlgebroidHom L L_Lie.toLeibnizAlgebroid),
        Function.Surjective π.toLinearMap ∧
        LinearMap.ker π.toLinearMap = leibnizKernel L ∧
        ∀ (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
          (L' : LieAlgebroid R A N) (φ : LeibnizAlgebroidHom L L'.toLeibnizAlgebroid),
          ∃! ψ : LeibnizAlgebroidHom L_Lie.toLeibnizAlgebroid L'.toLeibnizAlgebroid,
            ∀ x : M, ψ.toLinearMap (π.toLinearMap x) = φ.toLinearMap x) ∧
    (∀ (R A M : Type) [CommRing R] [CommRing A] [Algebra R A]
        [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
        (L : LeibnizAlgebroid R A M),
      ∀ u ∈ leibnizKernel L, L.anchor u = 0) ∧
    (∀ (R A M : Type) [CommRing R] [CommRing A] [Algebra R A]
        [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
        (L' : LieAlgebroid R A M),
      leibnizKernel L'.toLeibnizAlgebroid = ⊥ ∧
      (∀ x y : M, L'.bracket x y = -L'.bracket y x) ∧
      (∀ (a : A) (x y : M),
        L'.bracket (a • x) y = a • L'.bracket x y - (L'.anchor y a) • x)) ∧
    (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
        (L : LeibnizAlgebroid R R M),
      leibnizKernel L = Submodule.span R (Set.range fun x : M => L.bracket x x) ∧
      ∀ u ∈ leibnizKernel L, ∀ y : M, L.bracket u y = 0) ∧
    (∃ (M : Type) (_ : AddCommGroup M) (_ : Module (ℤ × ℤ) M)
        (L : LeibnizAlgebroid ℤ (ℤ × ℤ) M) (x y : M) (a : ℤ × ℤ),
      a • L.bracket x x ∉ Submodule.span ℤ (Set.range fun u : M => L.bracket u u) ∧
      L.bracket (a • L.bracket x x) y ≠ 0) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ L => part1 L,
   fun _ _ _ _ _ _ _ _ _ _ L _ hu => anchor_eq_zero_of_mem_leibnizKernel L hu,
   fun _ _ _ _ _ _ _ _ _ _ L' => part3 L',
   fun _ _ _ _ _ L => part4 L,
   part5⟩

end OMA.P_mo_489575

theorem OMA.solution : type_of% @OMA.S_mo_489575.main :=
  OMA.P_mo_489575.main_proof
