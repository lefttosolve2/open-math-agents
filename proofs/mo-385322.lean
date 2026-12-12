import OMAStatements.S_mo_385322

namespace OMA.P_mo_385322

open OMA.S_mo_385322

universe u

section AdjunctionAndFunctoriality

private lemma baseChange_ext {D B : Type u} [CommRing D] [CommRing B] {d : ℕ}
    {E : FreeAlgData D d} {ψ : D →+* B} {x y : BaseChange E ψ}
    (h : ∀ l, x.coord l = y.coord l) : x = y := by
  cases x; cases y; exact congrArg BaseChange.mk (funext h)

/-- Key evaluation lemma: pushing the universal evaluation of a polynomial `f ∈ D'[x_0, ..., x_{m-1}]`
    along any `D`-algebra homomorphism `h : D[X_{i,k}] →+* B` computes the evaluation of `f`
    at the tuple `y_i = ∑_k h(X_{i,k}) ⊗ e_k` in `B ⊗_D D'`. -/
private lemma eval₂_baseChangeFunctorMap {D B : Type u} [CommRing D] [CommRing B] {d m : ℕ}
    (E : FreeAlgData D d) (ψ : D →+* B)
    (h : MvPolynomial (Fin m × Fin d) D →+* B)
    (hcomm : h.comp MvPolynomial.C = ψ)
    (f : MvPolynomial (Fin m) (BaseChange E (RingHom.id D))) :
    baseChangeFunctorMap E MvPolynomial.C ψ h hcomm
      (MvPolynomial.eval₂ (baseChangeMap E MvPolynomial.C)
        (fun i => ⟨fun k => MvPolynomial.X (i, k)⟩) f) =
    MvPolynomial.eval₂ (baseChangeMap E ψ)
      (fun i => ⟨fun k => h (MvPolynomial.X (i, k))⟩) f := by
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (baseChangeFunctorMap E MvPolynomial.C ψ h hcomm).comp
      (baseChangeMap E MvPolynomial.C) = baseChangeMap E ψ := by
    ext z
    apply baseChange_ext
    intro l
    change h (MvPolynomial.C (z.coord l)) = ψ (z.coord l)
    exact congrArg (fun g => g (z.coord l)) hcomm
  rw [hcomp]
  rfl

/-- Evaluating `weilRel E P j l` along `h : D[X_{i,k}] →+* B` yields the `l`-th coordinate
    of `P.rels j` evaluated at `y_i = ∑_k h(X_{i,k}) ⊗ e_k`. -/
private lemma eval_weilRel {D B : Type u} [CommRing D] [CommRing B] {d m r : ℕ}
    (E : FreeAlgData D d)
    (P : AffinePres (BaseChange E (RingHom.id D)) m r)
    (ψ : D →+* B)
    (h : MvPolynomial (Fin m × Fin d) D →+* B)
    (hcomm : h.comp MvPolynomial.C = ψ)
    (j : Fin r) (l : Fin d) :
    h (weilRel E P j l) =
    (MvPolynomial.eval₂ (baseChangeMap E ψ)
      (fun i => ⟨fun k => h (MvPolynomial.X (i, k))⟩) (P.rels j)).coord l := by
  have hev := eval₂_baseChangeFunctorMap E ψ h hcomm (P.rels j)
  exact congrArg (fun z => z.coord l) hev

/-- Forward direction of the Weil restriction adjunction. -/
private noncomputable def weilAdjToFun {D B : Type u} [CommRing D] [CommRing B] {d m r : ℕ}
    (E : FreeAlgData D d)
    (P : AffinePres (BaseChange E (RingHom.id D)) m r)
    (ψ : D →+* B)
    (α : { α : WeilCoordRing E P →+* B // α.comp (weilStructMap E P) = ψ }) :
    { β : CoordRing P →+* BaseChange E ψ // β.comp (coordStructMap P) = baseChangeMap E ψ } := by
  let h : MvPolynomial (Fin m × Fin d) D →+* B :=
    α.1.comp (Ideal.Quotient.mk (weilIdeal E P))
  have hcomm : h.comp MvPolynomial.C = ψ := by
    change (α.1.comp (Ideal.Quotient.mk (weilIdeal E P))).comp MvPolynomial.C = ψ
    rw [RingHom.comp_assoc]
    exact α.2
  let y : Fin m → BaseChange E ψ := fun i => ⟨fun k => h (MvPolynomial.X (i, k))⟩
  have hker : ∀ p ∈ presIdeal P, MvPolynomial.eval₂Hom (baseChangeMap E ψ) y p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨j, rfl⟩
      apply baseChange_ext
      intro l
      change (MvPolynomial.eval₂ (baseChangeMap E ψ) y (P.rels j)).coord l = 0
      rw [← eval_weilRel E P ψ h hcomm j l]
      change α.1 (Ideal.Quotient.mk (weilIdeal E P) (weilRel E P j l)) = 0
      have hmem : weilRel E P j l ∈ weilIdeal E P :=
        Ideal.subset_span ⟨j, l, rfl⟩
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    · exact map_zero _
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro c a _ ha
      change MvPolynomial.eval₂Hom (baseChangeMap E ψ) y (c * a) = 0
      rw [map_mul, ha, mul_zero]
  refine ⟨Ideal.Quotient.lift (presIdeal P) (MvPolynomial.eval₂Hom (baseChangeMap E ψ) y) hker, ?_⟩
  ext z
  apply baseChange_ext
  intro l
  change (MvPolynomial.eval₂Hom (baseChangeMap E ψ) y (MvPolynomial.C z)).coord l =
    (baseChangeMap E ψ z).coord l
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]

/-- Inverse direction of the Weil restriction adjunction. -/
private noncomputable def weilAdjInvFun {D B : Type u} [CommRing D] [CommRing B] {d m r : ℕ}
    (E : FreeAlgData D d)
    (P : AffinePres (BaseChange E (RingHom.id D)) m r)
    (ψ : D →+* B)
    (β : { β : CoordRing P →+* BaseChange E ψ // β.comp (coordStructMap P) = baseChangeMap E ψ }) :
    { α : WeilCoordRing E P →+* B // α.comp (weilStructMap E P) = ψ } := by
  let x : Fin m × Fin d → B :=
    fun p => (β.1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X p.1))).coord p.2
  let h : MvPolynomial (Fin m × Fin d) D →+* B := MvPolynomial.eval₂Hom ψ x
  have hcomm : h.comp MvPolynomial.C = ψ := by
    ext c
    change MvPolynomial.eval₂ ψ x (MvPolynomial.C c) = ψ c
    exact MvPolynomial.eval₂_C ψ x c
  have hker : ∀ p ∈ weilIdeal E P, h p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨j, l, rfl⟩
      rw [eval_weilRel E P ψ h hcomm j l]
      have hy : (fun i => (⟨fun k => h (MvPolynomial.X (i, k))⟩ : BaseChange E ψ)) =
          fun i => β.1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X i)) := by
        funext i
        apply baseChange_ext
        intro k
        change MvPolynomial.eval₂ ψ x (MvPolynomial.X (i, k)) = x (i, k)
        exact MvPolynomial.eval₂_X ψ x (i, k)
      rw [hy]
      have hfactor : ∀ q : MvPolynomial (Fin m) (BaseChange E (RingHom.id D)),
          MvPolynomial.eval₂ (baseChangeMap E ψ)
            (fun i => β.1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X i))) q =
          β.1 (Ideal.Quotient.mk (presIdeal P) q) := by
        intro q
        have hEq : MvPolynomial.eval₂Hom (baseChangeMap E ψ)
            (fun i => β.1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X i))) =
            β.1.comp (Ideal.Quotient.mk (presIdeal P)) := by
          apply MvPolynomial.ringHom_ext
          · intro c
            change MvPolynomial.eval₂ (baseChangeMap E ψ) _ (MvPolynomial.C c) =
              β.1 (coordStructMap P c)
            rw [MvPolynomial.eval₂_C]
            exact (congrArg (fun g => g c) β.2).symm
          · intro i
            change MvPolynomial.eval₂ (baseChangeMap E ψ) _ (MvPolynomial.X i) =
              β.1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X i))
            exact MvPolynomial.eval₂_X _ _ i
        exact congrArg (fun g => g q) hEq
      rw [hfactor (P.rels j)]
      have hmem : P.rels j ∈ presIdeal P := Ideal.subset_span ⟨j, rfl⟩
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
      rfl
    · exact map_zero h
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro c a _ ha
      change h (c * a) = 0
      rw [map_mul, ha, mul_zero]
  refine ⟨Ideal.Quotient.lift (weilIdeal E P) h hker, ?_⟩
  ext c
  change MvPolynomial.eval₂ ψ x (MvPolynomial.C c) = ψ c
  exact MvPolynomial.eval₂_C ψ x c

/-- The explicit Weil restriction adjunction equivalence. -/
private noncomputable def weilAdjEquiv {D B : Type u} [CommRing D] [CommRing B] {d m r : ℕ}
    (E : FreeAlgData D d)
    (P : AffinePres (BaseChange E (RingHom.id D)) m r)
    (ψ : D →+* B) :
    { α : WeilCoordRing E P →+* B // α.comp (weilStructMap E P) = ψ } ≃
    { β : CoordRing P →+* BaseChange E ψ // β.comp (coordStructMap P) = baseChangeMap E ψ } where
  toFun := weilAdjToFun E P ψ
  invFun := weilAdjInvFun E P ψ
  left_inv α := by
    apply Subtype.ext
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.eval₂ ψ _ (MvPolynomial.C c) = α.1 (weilStructMap E P c)
      rw [MvPolynomial.eval₂_C]
      exact (congrArg (fun g => g c) α.2).symm
    · rintro ⟨i, k⟩
      change MvPolynomial.eval₂ ψ _ (MvPolynomial.X (i, k)) =
        α.1 (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X (i, k)))
      rw [MvPolynomial.eval₂_X]
      change (MvPolynomial.eval₂ (baseChangeMap E ψ)
        (fun j => ⟨fun l => α.1 (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X (j, l)))⟩)
        (MvPolynomial.X i)).coord k =
        α.1 (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X (i, k)))
      rw [MvPolynomial.eval₂_X]
  right_inv β := by
    apply Subtype.ext
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro z
      change MvPolynomial.eval₂ (baseChangeMap E ψ) _ (MvPolynomial.C z) = β.1 (coordStructMap P z)
      rw [MvPolynomial.eval₂_C]
      exact (congrArg (fun g => g z) β.2).symm
    · intro i
      change MvPolynomial.eval₂ (baseChangeMap E ψ) _ (MvPolynomial.X i) =
        β.1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X i))
      rw [MvPolynomial.eval₂_X]
      apply baseChange_ext
      intro k
      change MvPolynomial.eval₂ ψ _ (MvPolynomial.X (i, k)) =
        (β.1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X i))).coord k
      rw [MvPolynomial.eval₂_X]

private lemma weilAdjEquiv_toFun_X {D B : Type u} [CommRing D] [CommRing B] {d m r : ℕ}
    (E : FreeAlgData D d)
    (P : AffinePres (BaseChange E (RingHom.id D)) m r)
    (ψ : D →+* B)
    (α : { α : WeilCoordRing E P →+* B // α.comp (weilStructMap E P) = ψ })
    (i : Fin m) (k : Fin d) :
    ((weilAdjEquiv E P ψ α).1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X i))).coord k =
    α.1 (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X (i, k))) := by
  change (MvPolynomial.eval₂ (baseChangeMap E ψ)
    (fun j => ⟨fun l => α.1 (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X (j, l)))⟩)
    (MvPolynomial.X i)).coord k =
    α.1 (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X (i, k)))
  rw [MvPolynomial.eval₂_X]

/-- Naturality of the Weil restriction adjunction in `B`. -/
private lemma weilAdjEquiv_natural {D B₁ B₂ : Type u} [CommRing D] [CommRing B₁] [CommRing B₂]
    {d m r : ℕ}
    (E : FreeAlgData D d)
    (P : AffinePres (BaseChange E (RingHom.id D)) m r)
    (ψ₁ : D →+* B₁) (ψ₂ : D →+* B₂)
    (h : B₁ →+* B₂) (hcomm : h.comp ψ₁ = ψ₂)
    (α : { α : WeilCoordRing E P →+* B₁ // α.comp (weilStructMap E P) = ψ₁ }) :
    (weilAdjEquiv E P ψ₂ ⟨h.comp α.1, by rw [RingHom.comp_assoc, α.2, hcomm]⟩).1 =
    (baseChangeFunctorMap E ψ₁ ψ₂ h hcomm).comp (weilAdjEquiv E P ψ₁ α).1 := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro z
    change (weilAdjEquiv E P ψ₂ ⟨h.comp α.1, _⟩).1 (coordStructMap P z) =
      baseChangeFunctorMap E ψ₁ ψ₂ h hcomm ((weilAdjEquiv E P ψ₁ α).1 (coordStructMap P z))
    have h1 := congrArg (fun g => g z) (weilAdjEquiv E P ψ₂ ⟨h.comp α.1, by
      rw [RingHom.comp_assoc, α.2, hcomm]⟩).2
    have h2 := congrArg (fun g => g z) (weilAdjEquiv E P ψ₁ α).2
    rw [RingHom.comp_apply] at h1 h2
    rw [h1, h2]
    apply baseChange_ext
    intro l
    change ψ₂ (z.coord l) = h (ψ₁ (z.coord l))
    exact (congrArg (fun g => g (z.coord l)) hcomm).symm
  · intro i
    apply baseChange_ext
    intro k
    change ((weilAdjEquiv E P ψ₂ ⟨h.comp α.1, by rw [RingHom.comp_assoc, α.2, hcomm]⟩).1
      (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X i))).coord k =
      h (((weilAdjEquiv E P ψ₁ α).1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X i))).coord k)
    rw [weilAdjEquiv_toFun_X, weilAdjEquiv_toFun_X]
    rfl

/-- Part 2: Existence and uniqueness of the functorial morphism `Res(φ)`. -/
private lemma weil_functoriality {D : Type u} [CommRing D] {d : ℕ} (E : FreeAlgData D d)
    {m₁ r₁ m₂ r₂ : ℕ}
    (P₁ : AffinePres (BaseChange E (RingHom.id D)) m₁ r₁)
    (P₂ : AffinePres (BaseChange E (RingHom.id D)) m₂ r₂)
    (φ : CoordRing P₁ →+* CoordRing P₂)
    (hφ : φ.comp (coordStructMap P₁) = coordStructMap P₂) :
    ∃! (resφ : WeilCoordRing E P₁ →+* WeilCoordRing E P₂),
      resφ.comp (weilStructMap E P₁) = weilStructMap E P₂ ∧
      ∀ (B : Type u) [CommRing B] (ψ : D →+* B)
        (α : WeilCoordRing E P₂ →+* B),
        α.comp (weilStructMap E P₂) = ψ →
        ∀ (β₂ : CoordRing P₂ →+* BaseChange E ψ),
          β₂.comp (coordStructMap P₂) = baseChangeMap E ψ →
          (∀ i k, (β₂ (Ideal.Quotient.mk (presIdeal P₂) (MvPolynomial.X i))).coord k =
            α (Ideal.Quotient.mk (weilIdeal E P₂) (MvPolynomial.X (i, k)))) →
          ∀ i k,
            ((β₂.comp φ) (Ideal.Quotient.mk (presIdeal P₁) (MvPolynomial.X i))).coord k =
            (α.comp resφ) (Ideal.Quotient.mk (weilIdeal E P₁) (MvPolynomial.X (i, k))) := by
  let id₂ : { α : WeilCoordRing E P₂ →+* WeilCoordRing E P₂ //
      α.comp (weilStructMap E P₂) = weilStructMap E P₂ } :=
    ⟨RingHom.id _, RingHom.id_comp _⟩
  let η₂ := weilAdjEquiv E P₂ (weilStructMap E P₂) id₂
  let η₁ : { β : CoordRing P₁ →+* BaseChange E (weilStructMap E P₂) //
      β.comp (coordStructMap P₁) = baseChangeMap E (weilStructMap E P₂) } :=
    ⟨η₂.1.comp φ, by rw [RingHom.comp_assoc, hφ, η₂.2]⟩
  let resφ := (weilAdjEquiv E P₁ (weilStructMap E P₂)).symm η₁
  refine ⟨resφ.1, ⟨resφ.2, ?_⟩, ?_⟩
  · intro B _ ψ α hα β₂ hβ₂ hcompat i k
    have hβ₂_eq : β₂ = (weilAdjEquiv E P₂ ψ ⟨α, hα⟩).1 := by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro z
        change β₂ (coordStructMap P₂ z) = (weilAdjEquiv E P₂ ψ ⟨α, hα⟩).1 (coordStructMap P₂ z)
        have h1 := congrArg (fun g => g z) hβ₂
        have h2 := congrArg (fun g => g z) (weilAdjEquiv E P₂ ψ ⟨α, hα⟩).2
        rw [RingHom.comp_apply] at h1 h2
        rw [h1, h2]
      · intro j
        apply baseChange_ext
        intro l
        change (β₂ (Ideal.Quotient.mk (presIdeal P₂) (MvPolynomial.X j))).coord l =
          ((weilAdjEquiv E P₂ ψ ⟨α, hα⟩).1 (Ideal.Quotient.mk (presIdeal P₂) (MvPolynomial.X j))).coord l
        rw [hcompat j l, weilAdjEquiv_toFun_X]
    have hnat₂ := weilAdjEquiv_natural E P₂ (weilStructMap E P₂) ψ α hα id₂
    have hβ₂_nat : β₂ = (baseChangeFunctorMap E (weilStructMap E P₂) ψ α hα).comp η₂.1 := by
      rw [hβ₂_eq, ← hnat₂]
      have hα_eq : (⟨α, hα⟩ : { α : WeilCoordRing E P₂ →+* B // α.comp (weilStructMap E P₂) = ψ }) =
          ⟨α.comp id₂.1, by rw [RingHom.comp_assoc, id₂.2, hα]⟩ :=
        Subtype.ext (RingHom.comp_id α).symm
      rw [hα_eq]
    have hnat₁ := weilAdjEquiv_natural E P₁ (weilStructMap E P₂) ψ α hα resφ
    have hη₁_eq : (weilAdjEquiv E P₁ (weilStructMap E P₂) resφ).1 = η₂.1.comp φ := by
      have := (weilAdjEquiv E P₁ (weilStructMap E P₂)).apply_symm_apply η₁
      exact congrArg Subtype.val this
    rw [hβ₂_nat, RingHom.comp_assoc, ← hη₁_eq, ← hnat₁]
    exact weilAdjEquiv_toFun_X E P₁ ψ ⟨α.comp resφ.1, by rw [RingHom.comp_assoc, resφ.2, hα]⟩ i k
  · rintro g ⟨hg_struct, hg_compat⟩
    have hcomp_id := hg_compat (WeilCoordRing E P₂) (weilStructMap E P₂)
      (RingHom.id _) (RingHom.id_comp _) η₂.1 η₂.2 (fun i k => weilAdjEquiv_toFun_X E P₂ _ id₂ i k)
    have hη₁_eq : (weilAdjEquiv E P₁ (weilStructMap E P₂) resφ).1 = η₂.1.comp φ := by
      have := (weilAdjEquiv E P₁ (weilStructMap E P₂)).apply_symm_apply η₁
      exact congrArg Subtype.val this
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change g (weilStructMap E P₁ c) = resφ.1 (weilStructMap E P₁ c)
      have h1 := congrArg (fun f => f c) hg_struct
      have h2 := congrArg (fun f => f c) resφ.2
      rw [RingHom.comp_apply] at h1 h2
      rw [h1, h2]
    · rintro ⟨i, k⟩
      change g (Ideal.Quotient.mk (weilIdeal E P₁) (MvPolynomial.X (i, k))) =
        resφ.1 (Ideal.Quotient.mk (weilIdeal E P₁) (MvPolynomial.X (i, k)))
      have h1 := hcomp_id i k
      rw [RingHom.id_comp] at h1
      rw [← h1, ← hη₁_eq]
      exact weilAdjEquiv_toFun_X E P₁ (weilStructMap E P₂) resφ i k

end AdjunctionAndFunctoriality

section RamifiedGaussianExample

private lemma sum_fin2 {R : Type u} [AddCommMonoid R] (f : Fin 2 → R) :
    ∑ i : Fin 2, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  have hu : (Finset.univ : Finset (Fin 2)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by decide
  rw [hu]
  simp

private lemma gaussian_mul_coord0 {B : Type} [CommRing B] (ψ : ℤ →+* B)
    (x y : BaseChange gaussianAlgData ψ) :
    (x * y).coord ⟨0, by omega⟩ =
      x.coord ⟨0, by omega⟩ * y.coord ⟨0, by omega⟩ -
      x.coord ⟨1, by omega⟩ * y.coord ⟨1, by omega⟩ := by
  change ∑ a : Fin 2, ∑ b : Fin 2,
      x.coord a * y.coord b * ψ (gaussianAlgData.mulConst a b ⟨0, by omega⟩) = _
  simp only [sum_fin2, gaussianAlgData, map_one, map_zero, map_neg, mul_one, mul_zero,
    mul_neg, add_zero, zero_add, sub_eq_add_neg]

private lemma gaussian_mul_coord1 {B : Type} [CommRing B] (ψ : ℤ →+* B)
    (x y : BaseChange gaussianAlgData ψ) :
    (x * y).coord ⟨1, by omega⟩ =
      x.coord ⟨0, by omega⟩ * y.coord ⟨1, by omega⟩ +
      x.coord ⟨1, by omega⟩ * y.coord ⟨0, by omega⟩ := by
  change ∑ a : Fin 2, ∑ b : Fin 2,
      x.coord a * y.coord b * ψ (gaussianAlgData.mulConst a b ⟨1, by omega⟩) = _
  simp only [sum_fin2, gaussianAlgData, map_one, map_zero, mul_one, mul_zero, add_zero, zero_add]

private lemma part3a_ramification :
    let F2 := ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)
    let mod2 : ℤ →+* F2 := Ideal.Quotient.mk (Ideal.span ({(2 : ℤ)} : Set ℤ))
    let eps : BaseChange gaussianAlgData mod2 := ⟨fun _ => (1 : F2)⟩
    eps ≠ 0 ∧ eps * eps = 0 := by
  intro F2 mod2 eps
  have h10 : (1 : F2) ≠ 0 := by
    intro h
    have hmem : (1 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) :=
      Ideal.Quotient.eq_zero_iff_mem.mp h
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨k, hk⟩
    omega
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrArg (fun z => z.coord ⟨0, by omega⟩) h
    exact h10 h0
  · apply baseChange_ext
    intro l
    rcases l with ⟨val, hval⟩
    match val, hval with
    | 0, _ =>
      rw [gaussian_mul_coord0]
      change (1 : F2) * 1 - 1 * 1 = 0
      rw [sub_self]
    | 1, _ =>
      rw [gaussian_mul_coord1]
      change (1 : F2) * 1 + 1 * 1 = 0
      rw [mul_one]
      have h2 : mod2 2 = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton 2))
      have h11 : (1 : F2) + 1 = mod2 2 := by
        change mod2 1 + mod2 1 = mod2 (1 + 1)
        rw [map_add]
      rw [h11, h2]
    | _ + 2, hval => omega

private lemma eval₂_gm_poly {A S : Type u} [CommRing A] [CommRing S]
    (f : A →+* S) (y : Fin 2 → S) :
    MvPolynomial.eval₂ f y
      (MvPolynomial.X (⟨0, by omega⟩ : Fin 2) * MvPolynomial.X (⟨1, by omega⟩ : Fin 2) - 1) =
    y ⟨0, by omega⟩ * y ⟨1, by omega⟩ - 1 := by
  rw [← MvPolynomial.coe_eval₂Hom, map_sub, map_mul, map_one,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']

private lemma ringHom_gm_poly {A S : Type u} [CommRing A] [CommRing S]
    (g : MvPolynomial (Fin 2) A →+* S)
    (h0 : g (MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.X ⟨1, by omega⟩ - 1) = 0) :
    g (MvPolynomial.X ⟨0, by omega⟩) * g (MvPolynomial.X ⟨1, by omega⟩) = 1 := by
  rw [map_sub g, map_mul g, map_one g] at h0
  exact sub_eq_zero.mp h0

private lemma part3b_explicit_equations :
    weilRel gaussianAlgData gmGaussianPres ⟨0, by omega⟩ ⟨0, by omega⟩ =
      MvPolynomial.X (⟨0, by omega⟩, ⟨0, by omega⟩) *
        MvPolynomial.X (⟨1, by omega⟩, ⟨0, by omega⟩) -
      MvPolynomial.X (⟨0, by omega⟩, ⟨1, by omega⟩) *
        MvPolynomial.X (⟨1, by omega⟩, ⟨1, by omega⟩) - 1 ∧
    weilRel gaussianAlgData gmGaussianPres ⟨0, by omega⟩ ⟨1, by omega⟩ =
      MvPolynomial.X (⟨0, by omega⟩, ⟨0, by omega⟩) *
        MvPolynomial.X (⟨1, by omega⟩, ⟨1, by omega⟩) +
      MvPolynomial.X (⟨0, by omega⟩, ⟨1, by omega⟩) *
        MvPolynomial.X (⟨1, by omega⟩, ⟨0, by omega⟩) := by
  let yU : Fin 2 → BaseChange gaussianAlgData (MvPolynomial.C (σ := Fin 2 × Fin 2) (R := ℤ)) :=
    fun i => ⟨fun k => MvPolynomial.X (i, k)⟩
  have hev : MvPolynomial.eval₂ (baseChangeMap gaussianAlgData MvPolynomial.C) yU
      (gmGaussianPres.rels ⟨0, by omega⟩) = yU ⟨0, by omega⟩ * yU ⟨1, by omega⟩ - 1 :=
    eval₂_gm_poly (baseChangeMap gaussianAlgData MvPolynomial.C) yU
  constructor
  · change (MvPolynomial.eval₂ (baseChangeMap gaussianAlgData MvPolynomial.C) yU
      (gmGaussianPres.rels ⟨0, by omega⟩)).coord ⟨0, by omega⟩ = _
    rw [hev, sub_eq_add_neg]
    change (yU ⟨0, by omega⟩ * yU ⟨1, by omega⟩).coord ⟨0, by omega⟩ +
      -((1 : BaseChange gaussianAlgData MvPolynomial.C).coord ⟨0, by omega⟩) = _
    rw [gaussian_mul_coord0]
    change _ + -(MvPolynomial.C (gaussianAlgData.oneCoord ⟨0, by omega⟩)) = _
    simp [yU, gaussianAlgData, sub_eq_add_neg]
  · change (MvPolynomial.eval₂ (baseChangeMap gaussianAlgData MvPolynomial.C) yU
      (gmGaussianPres.rels ⟨0, by omega⟩)).coord ⟨1, by omega⟩ = _
    rw [hev, sub_eq_add_neg]
    change (yU ⟨0, by omega⟩ * yU ⟨1, by omega⟩).coord ⟨1, by omega⟩ +
      -((1 : BaseChange gaussianAlgData MvPolynomial.C).coord ⟨1, by omega⟩) = _
    rw [gaussian_mul_coord1]
    change _ + -(MvPolynomial.C (gaussianAlgData.oneCoord ⟨1, by omega⟩)) = _
    simp [yU, gaussianAlgData]

/-- Polymorphic forward map `Hom_{A-Alg}(A[x, y]/(xy - 1), S) → {(x, y) ∈ S² | xy = 1}`. -/
private noncomputable def gmHomToFun {A S : Type u} [CommRing A] [CommRing S]
    (P : AffinePres A 2 1)
    (hP : ∀ j : Fin 1, P.rels j =
      MvPolynomial.X (⟨0, by omega⟩ : Fin 2) * MvPolynomial.X (⟨1, by omega⟩ : Fin 2) - 1)
    (η : A →+* S)
    (β : { β : CoordRing P →+* S // β.comp (coordStructMap P) = η }) :
    { p : S × S // p.1 * p.2 = 1 } :=
  ⟨(β.1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X ⟨0, by omega⟩)),
    β.1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X ⟨1, by omega⟩))), by
    have hmem : MvPolynomial.X (⟨0, by omega⟩ : Fin 2) *
        MvPolynomial.X (⟨1, by omega⟩ : Fin 2) - 1 ∈ presIdeal P := by
      rw [← hP ⟨0, by omega⟩]
      exact Ideal.subset_span ⟨⟨0, by omega⟩, rfl⟩
    have h0 : (β.1.comp (Ideal.Quotient.mk (presIdeal P)))
        (MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.X ⟨1, by omega⟩ - 1) = 0 := by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    exact ringHom_gm_poly (β.1.comp (Ideal.Quotient.mk (presIdeal P))) h0⟩

/-- Polymorphic inverse map `{(x, y) ∈ S² | xy = 1} → Hom_{A-Alg}(A[x, y]/(xy - 1), S)`. -/
private noncomputable def gmHomInvFun {A S : Type u} [CommRing A] [CommRing S]
    (P : AffinePres A 2 1)
    (hP : ∀ j : Fin 1, P.rels j =
      MvPolynomial.X (⟨0, by omega⟩ : Fin 2) * MvPolynomial.X (⟨1, by omega⟩ : Fin 2) - 1)
    (η : A →+* S)
    (p : { p : S × S // p.1 * p.2 = 1 }) :
    { β : CoordRing P →+* S // β.comp (coordStructMap P) = η } :=
  let y : Fin 2 → S := fun i => if i.val = 0 then p.1.1 else p.1.2
  have hker : ∀ q ∈ presIdeal P, MvPolynomial.eval₂Hom η y q = 0 := by
    have hle : Ideal.span (Set.range P.rels) ≤ RingHom.ker (MvPolynomial.eval₂Hom η y) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, hP j, map_sub, map_mul, map_one,
          MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      exact sub_eq_zero.mpr p.2
    exact fun q hq => hle hq
  ⟨Ideal.Quotient.lift (presIdeal P) (MvPolynomial.eval₂Hom η y) hker, by
    ext z
    exact MvPolynomial.eval₂Hom_C η y z⟩

private lemma gmHomInvFun_mk {A S : Type u} [CommRing A] [CommRing S]
    (P : AffinePres A 2 1)
    (hP : ∀ j : Fin 1, P.rels j =
      MvPolynomial.X (⟨0, by omega⟩ : Fin 2) * MvPolynomial.X (⟨1, by omega⟩ : Fin 2) - 1)
    (η : A →+* S) (p : { p : S × S // p.1 * p.2 = 1 }) (q : MvPolynomial (Fin 2) A) :
    (gmHomInvFun P hP η p).1 (Ideal.Quotient.mk (presIdeal P) q) =
    MvPolynomial.eval₂Hom η (fun i : Fin 2 => if i.val = 0 then p.1.1 else p.1.2) q := rfl

/-- Polymorphic bijection between `A`-algebra maps `A[x, y]/(xy - 1) →+* S` and pairs
    `(x, y) ∈ S × S` with `x * y = 1`. -/
private noncomputable def gmHomEquiv {A S : Type u} [CommRing A] [CommRing S]
    (P : AffinePres A 2 1)
    (hP : ∀ j : Fin 1, P.rels j =
      MvPolynomial.X (⟨0, by omega⟩ : Fin 2) * MvPolynomial.X (⟨1, by omega⟩ : Fin 2) - 1)
    (η : A →+* S) :
    { β : CoordRing P →+* S // β.comp (coordStructMap P) = η } ≃
    { p : S × S // p.1 * p.2 = 1 } where
  toFun := gmHomToFun P hP η
  invFun := gmHomInvFun P hP η
  left_inv β := by
    apply Subtype.ext
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [RingHom.comp_apply, RingHom.comp_apply,
          gmHomInvFun_mk, MvPolynomial.eval₂Hom_C]
      exact (congrArg (fun g => g z) β.2).symm
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply,
          gmHomInvFun_mk, MvPolynomial.eval₂Hom_X']
      rcases i with ⟨val, hval⟩
      match val, hval with
      | 0, _ => rfl
      | 1, _ => rfl
      | _ + 2, hval => omega
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change (gmHomInvFun P hP η p).1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X ⟨0, by omega⟩)) = p.1.1
      rw [gmHomInvFun_mk, MvPolynomial.eval₂Hom_X']
      rfl
    · change (gmHomInvFun P hP η p).1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X ⟨1, by omega⟩)) = p.1.2
      rw [gmHomInvFun_mk, MvPolynomial.eval₂Hom_X']
      rfl

/-- Bijection between `B`-points of `Res_{ℤ[i]/ℤ}(𝔾_m)` and pairs `(x, y) ∈ (B ⊗ ℤ[i])²`
    satisfying `x * y = 1`. -/
private noncomputable def gmPointsEquiv {B : Type} [CommRing B] (ψ : ℤ →+* B) :
    { α : WeilCoordRing gaussianAlgData gmGaussianPres →+* B //
      α.comp (weilStructMap gaussianAlgData gmGaussianPres) = ψ } ≃
    { p : BaseChange gaussianAlgData ψ × BaseChange gaussianAlgData ψ // p.1 * p.2 = 1 } :=
  (weilAdjEquiv gaussianAlgData gmGaussianPres ψ).trans
    (gmHomEquiv gmGaussianPres (fun _ => rfl) (baseChangeMap gaussianAlgData ψ))

private lemma gaussian_unit_inv_unique {B : Type} [CommRing B] (ψ : ℤ →+* B)
    {x y₁ y₂ : BaseChange gaussianAlgData ψ} (h1 : x * y₁ = 1) (h2 : x * y₂ = 1) :
    y₁ = y₂ := by
  calc y₁ = 1 * y₁ := (one_mul y₁).symm
    _ = (x * y₂) * y₁ := by rw [h2]
    _ = y₂ * (x * y₁) := by rw [mul_comm x y₂, mul_assoc]
    _ = y₂ * 1 := by rw [h1]
    _ = y₂ := mul_one y₂

private lemma int_gaussian_unit_cases (a b c d : ℤ)
    (h0 : a * c - b * d = 1) (h1 : a * d + b * c = 0) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  have hnorm : (a * a + b * b) * (c * c + d * d) = 1 := by
    have hsq : (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) =
        (a * a + b * b) * (c * c + d * d) := by
      have e1 : (a * c - b * d) * (a * c - b * d) =
          a * a * (c * c) + b * b * (d * d) - 2 * (a * b * c * d) := by
        rw [sub_mul, mul_sub, mul_sub]
        have t1 : a * c * (a * c) = a * a * (c * c) := by simp only [mul_left_comm, mul_comm]
        have t2 : b * d * (b * d) = b * b * (d * d) := by simp only [mul_left_comm, mul_comm]
        have t3 : a * c * (b * d) = a * b * c * d := by simp only [mul_left_comm, mul_comm]
        have t4 : b * d * (a * c) = a * b * c * d := by simp only [mul_left_comm, mul_comm]
        rw [t1, t2, t3, t4]
        omega
      have e2 : (a * d + b * c) * (a * d + b * c) =
          a * a * (d * d) + b * b * (c * c) + 2 * (a * b * c * d) := by
        rw [add_mul, mul_add, mul_add]
        have t1 : a * d * (a * d) = a * a * (d * d) := by simp only [mul_left_comm, mul_comm]
        have t2 : b * c * (b * c) = b * b * (c * c) := by simp only [mul_left_comm, mul_comm]
        have t3 : a * d * (b * c) = a * b * c * d := by simp only [mul_left_comm, mul_comm]
        have t4 : b * c * (a * d) = a * b * c * d := by simp only [mul_left_comm, mul_comm]
        rw [t1, t2, t3, t4]
        omega
      rw [e1, e2, add_mul, mul_add, mul_add]
      omega
    rw [← hsq, h0, h1]
    simp
  have ha2 : 0 ≤ a * a := mul_self_nonneg a
  have hb2 : 0 ≤ b * b := mul_self_nonneg b
  have hc2 : 0 ≤ c * c := mul_self_nonneg c
  have hd2 : 0 ≤ d * d := mul_self_nonneg d
  have hab_pos : 1 ≤ a * a + b * b := by
    by_contra hlt
    have h0' : a * a + b * b = 0 := by omega
    rw [h0', zero_mul] at hnorm
    omega
  have hcd_pos : 1 ≤ c * c + d * d := by
    by_contra hlt
    have h0' : c * c + d * d = 0 := by omega
    rw [h0', mul_zero] at hnorm
    omega
  have hab1 : a * a + b * b = 1 := by
    by_contra hne
    have hge : 2 ≤ a * a + b * b := by omega
    have : 2 * 1 ≤ (a * a + b * b) * (c * c + d * d) :=
      Int.mul_le_mul hge hcd_pos (by omega) (by omega)
    omega
  have ha_le : a * a ≤ 1 := by omega
  have hb_le : b * b ≤ 1 := by omega
  have ha_cases : a = 0 ∨ a = 1 ∨ a = -1 := by
    by_contra hnot
    have hge2 : 2 ≤ a ∨ a ≤ -2 := by omega
    rcases hge2 with h2 | hm2
    · have : 4 ≤ a * a := Int.mul_le_mul h2 h2 (by omega) (by omega)
      omega
    · have h2 : 2 ≤ -a := by omega
      have : 4 ≤ (-a) * (-a) := Int.mul_le_mul h2 h2 (by omega) (by omega)
      rw [neg_mul_neg] at this
      omega
  have hb_cases : b = 0 ∨ b = 1 ∨ b = -1 := by
    by_contra hnot
    have hge2 : 2 ≤ b ∨ b ≤ -2 := by omega
    rcases hge2 with h2 | hm2
    · have : 4 ≤ b * b := Int.mul_le_mul h2 h2 (by omega) (by omega)
      omega
    · have h2 : 2 ≤ -b := by omega
      have : 4 ≤ (-b) * (-b) := Int.mul_le_mul h2 h2 (by omega) (by omega)
      rw [neg_mul_neg] at this
      omega
  rcases ha_cases with rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl <;>
    simp at hab1 ⊢

private lemma part3c_int_points :
    Nonempty ({ α : WeilCoordRing gaussianAlgData gmGaussianPres →+* ℤ //
      α.comp (weilStructMap gaussianAlgData gmGaussianPres) = RingHom.id ℤ } ≃ Fin 4) := by
  let e1 := gmPointsEquiv (RingHom.id ℤ)
  let mkPt : Fin 4 → { p : BaseChange gaussianAlgData (RingHom.id ℤ) ×
      BaseChange gaussianAlgData (RingHom.id ℤ) // p.1 * p.2 = 1 } := fun k =>
    match k with
    | ⟨0, _⟩ => ⟨(⟨fun i => if i.val = 0 then 1 else 0⟩, ⟨fun i => if i.val = 0 then 1 else 0⟩), by
        apply baseChange_ext; intro l; rcases l with ⟨v, hv⟩; match v, hv with
        | 0, _ => rw [gaussian_mul_coord0]; change (1 : ℤ) * 1 - 0 * 0 = 1; rfl
        | 1, _ => rw [gaussian_mul_coord1]; change (1 : ℤ) * 0 + 0 * 1 = 0; rfl
        | _ + 2, hv => omega⟩
    | ⟨1, _⟩ => ⟨(⟨fun i => if i.val = 0 then -1 else 0⟩, ⟨fun i => if i.val = 0 then -1 else 0⟩), by
        apply baseChange_ext; intro l; rcases l with ⟨v, hv⟩; match v, hv with
        | 0, _ => rw [gaussian_mul_coord0]; change (-1 : ℤ) * (-1) - 0 * 0 = 1; rfl
        | 1, _ => rw [gaussian_mul_coord1]; change (-1 : ℤ) * 0 + 0 * (-1) = 0; rfl
        | _ + 2, hv => omega⟩
    | ⟨2, _⟩ => ⟨(⟨fun i => if i.val = 0 then 0 else 1⟩, ⟨fun i => if i.val = 0 then 0 else -1⟩), by
        apply baseChange_ext; intro l; rcases l with ⟨v, hv⟩; match v, hv with
        | 0, _ => rw [gaussian_mul_coord0]; change (0 : ℤ) * 0 - 1 * (-1) = 1; rfl
        | 1, _ => rw [gaussian_mul_coord1]; change (0 : ℤ) * (-1) + 1 * 0 = 0; rfl
        | _ + 2, hv => omega⟩
    | ⟨3, _⟩ => ⟨(⟨fun i => if i.val = 0 then 0 else -1⟩, ⟨fun i => if i.val = 0 then 0 else 1⟩), by
        apply baseChange_ext; intro l; rcases l with ⟨v, hv⟩; match v, hv with
        | 0, _ => rw [gaussian_mul_coord0]; change (0 : ℤ) * 0 - (-1) * 1 = 1; rfl
        | 1, _ => rw [gaussian_mul_coord1]; change (0 : ℤ) * 1 + (-1) * 0 = 0; rfl
        | _ + 2, hv => omega⟩
  let toFin4 : { p : BaseChange gaussianAlgData (RingHom.id ℤ) ×
      BaseChange gaussianAlgData (RingHom.id ℤ) // p.1 * p.2 = 1 } → Fin 4 := fun p =>
    let a := p.1.1.coord ⟨0, by omega⟩
    let b := p.1.1.coord ⟨1, by omega⟩
    if a = 1 then ⟨0, by omega⟩
    else if a = -1 then ⟨1, by omega⟩
    else if b = 1 then ⟨2, by omega⟩
    else ⟨3, by omega⟩
  refine ⟨e1.trans
    { toFun := toFin4
      invFun := mkPt
      left_inv := ?_
      right_inv := ?_ }⟩
  · intro p
    have h0 := congrArg (fun z => z.coord ⟨0, by omega⟩) p.2
    have h1 := congrArg (fun z => z.coord ⟨1, by omega⟩) p.2
    rw [gaussian_mul_coord0] at h0
    rw [gaussian_mul_coord1] at h1
    change p.1.1.coord ⟨0, by omega⟩ * p.1.2.coord ⟨0, by omega⟩ -
      p.1.1.coord ⟨1, by omega⟩ * p.1.2.coord ⟨1, by omega⟩ = 1 at h0
    change p.1.1.coord ⟨0, by omega⟩ * p.1.2.coord ⟨1, by omega⟩ +
      p.1.1.coord ⟨1, by omega⟩ * p.1.2.coord ⟨0, by omega⟩ = 0 at h1
    have hcases := int_gaussian_unit_cases _ _ _ _ h0 h1
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hidx : toFin4 p = ⟨0, by omega⟩ := by dsimp only [toFin4]; rw [ha]; rfl
      rw [hidx]
      apply Subtype.ext
      have hx : p.1.1 = (mkPt ⟨0, by omega⟩).1.1 := by
        apply baseChange_ext; intro l; rcases l with ⟨v, hv⟩
        match v, hv with | 0, _ => exact ha | 1, _ => exact hb | _ + 2, hv => omega
      have hy : p.1.2 = (mkPt ⟨0, by omega⟩).1.2 :=
        gaussian_unit_inv_unique (RingHom.id ℤ) (hx ▸ p.2) (mkPt ⟨0, by omega⟩).2
      exact Prod.ext hx.symm hy.symm
    · have hidx : toFin4 p = ⟨1, by omega⟩ := by dsimp only [toFin4]; rw [ha]; rfl
      rw [hidx]
      apply Subtype.ext
      have hx : p.1.1 = (mkPt ⟨1, by omega⟩).1.1 := by
        apply baseChange_ext; intro l; rcases l with ⟨v, hv⟩
        match v, hv with | 0, _ => exact ha | 1, _ => exact hb | _ + 2, hv => omega
      have hy : p.1.2 = (mkPt ⟨1, by omega⟩).1.2 :=
        gaussian_unit_inv_unique (RingHom.id ℤ) (hx ▸ p.2) (mkPt ⟨1, by omega⟩).2
      exact Prod.ext hx.symm hy.symm
    · have hidx : toFin4 p = ⟨2, by omega⟩ := by dsimp only [toFin4]; rw [ha, hb]; rfl
      rw [hidx]
      apply Subtype.ext
      have hx : p.1.1 = (mkPt ⟨2, by omega⟩).1.1 := by
        apply baseChange_ext; intro l; rcases l with ⟨v, hv⟩
        match v, hv with | 0, _ => exact ha | 1, _ => exact hb | _ + 2, hv => omega
      have hy : p.1.2 = (mkPt ⟨2, by omega⟩).1.2 :=
        gaussian_unit_inv_unique (RingHom.id ℤ) (hx ▸ p.2) (mkPt ⟨2, by omega⟩).2
      exact Prod.ext hx.symm hy.symm
    · have hidx : toFin4 p = ⟨3, by omega⟩ := by dsimp only [toFin4]; rw [ha, hb]; rfl
      rw [hidx]
      apply Subtype.ext
      have hx : p.1.1 = (mkPt ⟨3, by omega⟩).1.1 := by
        apply baseChange_ext; intro l; rcases l with ⟨v, hv⟩
        match v, hv with | 0, _ => exact ha | 1, _ => exact hb | _ + 2, hv => omega
      have hy : p.1.2 = (mkPt ⟨3, by omega⟩).1.2 :=
        gaussian_unit_inv_unique (RingHom.id ℤ) (hx ▸ p.2) (mkPt ⟨3, by omega⟩).2
      exact Prod.ext hx.symm hy.symm
  · intro k
    rcases k with ⟨v, hv⟩
    match v, hv with
    | 0, _ => simp [toFin4, mkPt]
    | 1, _ => simp [toFin4, mkPt]
    | 2, _ => simp [toFin4, mkPt]
    | 3, _ => simp [toFin4, mkPt]
    | _ + 4, hv => omega

private lemma f2_eq_zero_or_one (x : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) :
    x = 0 ∨ x = 1 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmod : z % 2 = 0 ∨ z % 2 = 1 := by omega
  have hdiv : z = 2 * (z / 2) + z % 2 := by omega
  rcases hmod with h0 | h1
  · left
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨z / 2, by omega⟩
  · right
    have hsub : Ideal.Quotient.mk (Ideal.span ({(2 : ℤ)} : Set ℤ)) z - 1 = 0 := by
      change Ideal.Quotient.mk (Ideal.span ({(2 : ℤ)} : Set ℤ)) z -
        Ideal.Quotient.mk (Ideal.span ({(2 : ℤ)} : Set ℤ)) 1 = 0
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨z / 2, by omega⟩
    exact sub_eq_zero.mp hsub

private lemma part3c_f2_points :
    let F2 := ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)
    let mod2 : ℤ →+* F2 := Ideal.Quotient.mk (Ideal.span ({(2 : ℤ)} : Set ℤ))
    Nonempty ({ α : WeilCoordRing gaussianAlgData gmGaussianPres →+* F2 //
      α.comp (weilStructMap gaussianAlgData gmGaussianPres) = mod2 } ≃ Fin 2) := by
  intro F2 mod2
  have h10 : (1 : F2) ≠ 0 := by
    intro h
    have hmem : (1 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) :=
      Ideal.Quotient.eq_zero_iff_mem.mp h
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨k, hk⟩
    omega
  have hneg1 : (-1 : F2) = 1 := by
    have h2 : mod2 2 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton 2))
    have h11 : (1 : F2) + 1 = 0 := by
      have : (1 : F2) + 1 = mod2 2 := by
        change mod2 1 + mod2 1 = mod2 (1 + 1)
        rw [map_add]
      rw [this, h2]
    calc (-1 : F2) = -1 + 0 := (add_zero _).symm
      _ = -1 + (1 + 1) := by rw [h11]
      _ = (-1 + 1) + 1 := (add_assoc _ _ _).symm
      _ = 1 := by rw [neg_add_cancel, zero_add]
  let e1 := gmPointsEquiv mod2
  let mkPt : Fin 2 → { p : BaseChange gaussianAlgData mod2 ×
      BaseChange gaussianAlgData mod2 // p.1 * p.2 = 1 } := fun k =>
    match k with
    | ⟨0, _⟩ => ⟨(⟨fun i => if i.val = 0 then (1 : F2) else 0⟩,
        ⟨fun i => if i.val = 0 then (1 : F2) else 0⟩), by
        apply baseChange_ext; intro l; rcases l with ⟨v, hv⟩; match v, hv with
        | 0, _ =>
          rw [gaussian_mul_coord0]
          change (1 : F2) * 1 - 0 * 0 = mod2 1
          simp
        | 1, _ =>
          rw [gaussian_mul_coord1]
          change (1 : F2) * 0 + 0 * 1 = mod2 0
          simp
        | _ + 2, hv => omega⟩
    | ⟨1, _⟩ => ⟨(⟨fun i => if i.val = 0 then (0 : F2) else 1⟩,
        ⟨fun i => if i.val = 0 then (0 : F2) else 1⟩), by
        apply baseChange_ext; intro l; rcases l with ⟨v, hv⟩; match v, hv with
        | 0, _ =>
          rw [gaussian_mul_coord0]
          change (0 : F2) * 0 - 1 * 1 = mod2 1
          simp [hneg1]
        | 1, _ =>
          rw [gaussian_mul_coord1]
          change (0 : F2) * 1 + 1 * 0 = mod2 0
          simp
        | _ + 2, hv => omega⟩
  classical
  let toFin2 : { p : BaseChange gaussianAlgData mod2 ×
      BaseChange gaussianAlgData mod2 // p.1 * p.2 = 1 } → Fin 2 := fun p =>
    if p.1.1.coord ⟨0, by omega⟩ = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  refine ⟨e1.trans
    { toFun := toFin2
      invFun := mkPt
      left_inv := ?_
      right_inv := ?_ }⟩
  · intro p
    have h0 := congrArg (fun z => z.coord ⟨0, by omega⟩) p.2
    have h1 := congrArg (fun z => z.coord ⟨1, by omega⟩) p.2
    rw [gaussian_mul_coord0] at h0
    rw [gaussian_mul_coord1] at h1
    change p.1.1.coord ⟨0, by omega⟩ * p.1.2.coord ⟨0, by omega⟩ -
      p.1.1.coord ⟨1, by omega⟩ * p.1.2.coord ⟨1, by omega⟩ = 1 at h0
    change p.1.1.coord ⟨0, by omega⟩ * p.1.2.coord ⟨1, by omega⟩ +
      p.1.1.coord ⟨1, by omega⟩ * p.1.2.coord ⟨0, by omega⟩ = 0 at h1
    rcases f2_eq_zero_or_one (p.1.1.coord ⟨0, by omega⟩) with ha | ha <;>
    rcases f2_eq_zero_or_one (p.1.1.coord ⟨1, by omega⟩) with hb | hb
    · rw [ha, hb] at h0
      simp only [zero_mul, sub_self] at h0
      exact (h10 h0.symm).elim
    · have hidx : toFin2 p = ⟨1, by omega⟩ := by
        dsimp only [toFin2]; rw [ha]; exact if_neg h10.symm
      rw [hidx]
      apply Subtype.ext
      have hx : p.1.1 = (mkPt ⟨1, by omega⟩).1.1 := by
        apply baseChange_ext; intro l; rcases l with ⟨v, hv⟩
        match v, hv with | 0, _ => exact ha | 1, _ => exact hb | _ + 2, hv => omega
      have hy : p.1.2 = (mkPt ⟨1, by omega⟩).1.2 :=
        gaussian_unit_inv_unique mod2 (hx ▸ p.2) (mkPt ⟨1, by omega⟩).2
      exact Prod.ext hx.symm hy.symm
    · have hidx : toFin2 p = ⟨0, by omega⟩ := by
        dsimp only [toFin2]; rw [ha]; exact if_pos rfl
      rw [hidx]
      apply Subtype.ext
      have hx : p.1.1 = (mkPt ⟨0, by omega⟩).1.1 := by
        apply baseChange_ext; intro l; rcases l with ⟨v, hv⟩
        match v, hv with | 0, _ => exact ha | 1, _ => exact hb | _ + 2, hv => omega
      have hy : p.1.2 = (mkPt ⟨0, by omega⟩).1.2 :=
        gaussian_unit_inv_unique mod2 (hx ▸ p.2) (mkPt ⟨0, by omega⟩).2
      exact Prod.ext hx.symm hy.symm
    · rw [ha, hb] at h0 h1
      simp only [one_mul] at h0 h1
      have hsub_add : p.1.2.coord ⟨0, by omega⟩ - p.1.2.coord ⟨1, by omega⟩ =
          p.1.2.coord ⟨1, by omega⟩ + p.1.2.coord ⟨0, by omega⟩ := by
        rw [sub_eq_add_neg, add_comm]
        congr 1
        have hneg : ∀ t : F2, -t = t := fun t => by
          rw [← neg_one_mul, hneg1, one_mul]
        exact hneg _
      rw [hsub_add, h1] at h0
      exact (h10 h0.symm).elim
  · intro k
    rcases k with ⟨v, hv⟩
    match v, hv with
    | 0, _ => simp [toFin2, mkPt]
    | 1, _ => simp [toFin2, mkPt, h10.symm]
    | _ + 2, hv => omega

end RamifiedGaussianExample

end OMA.P_mo_385322

theorem OMA.solution : type_of% @OMA.S_mo_385322.main :=
  ⟨fun _ _ _ _ _ E P =>
      ⟨fun _ _ ψ => OMA.P_mo_385322.weilAdjEquiv E P ψ,
       fun _ _ _ _ ψ₁ ψ₂ h hcomm α => OMA.P_mo_385322.weilAdjEquiv_natural E P ψ₁ ψ₂ h hcomm α⟩,
   fun _ _ _ E _ _ _ _ P₁ P₂ φ hφ => OMA.P_mo_385322.weil_functoriality E P₁ P₂ φ hφ,
   ⟨OMA.P_mo_385322.part3a_ramification,
    OMA.P_mo_385322.part3b_explicit_equations,
    ⟨OMA.P_mo_385322.part3c_int_points, OMA.P_mo_385322.part3c_f2_points⟩⟩⟩
