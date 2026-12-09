import OMAStatements.S_mo_325381

namespace OMA.P_mo_325381

open OMA.S_mo_325381

/-! ## Part 1: Basic Kähler Differential & Functoriality Lemmas -/

private lemma lmul_apply {R : Type} [CommRing R] [Algebra ℂ R] (a x : R) :
    Algebra.lmul ℂ R a x = a * x := rfl

private lemma compDer_apply {R M N : Type} [CommRing R] [Algebra ℂ R]
    [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N]
    (f : M →ₗ[R] N) (D : Derivation ℂ R M) (x : R) :
    (f.compDer D) x = f (D x) := rfl

private lemma kaehlerMap_D {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (ρ : A →ₐ[ℂ] B) (x : A) :
    kaehlerMap ρ (KaehlerDifferential.D ℂ A x) = KaehlerDifferential.D ℂ B (ρ x) := by
  let _ : Algebra A B := ρ.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun r => (ρ.commutes r).symm)
  exact KaehlerDifferential.map_D ℂ ℂ A B x

private lemma kaehlerMap_smul {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (ρ : A →ₐ[ℂ] B) (a : A) (ω : KaehlerDifferential ℂ A) :
    kaehlerMap ρ (a • ω) = (ρ a) • kaehlerMap ρ ω := by
  let _ : Algebra A B := ρ.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun r => (ρ.commutes r).symm)
  change (KaehlerDifferential.map ℂ ℂ A B) (a • ω) = (ρ a) • (KaehlerDifferential.map ℂ ℂ A B) ω
  rw [map_smul]
  rfl

private lemma kaehlerMap_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] (ρ : A →ₐ[ℂ] B) (σ : B →ₐ[ℂ] C)
    (ω : KaehlerDifferential ℂ A) :
    kaehlerMap σ (kaehlerMap ρ ω) = kaehlerMap (σ.comp ρ) ω := by
  let _ : Algebra A C := (σ.comp ρ).toRingHom.toAlgebra
  let _ : IsScalarTower ℂ A C :=
    IsScalarTower.of_algebraMap_eq (fun r => ((σ.comp ρ).commutes r).symm)
  let f₁ : KaehlerDifferential ℂ A →ₗ[A] KaehlerDifferential ℂ C :=
    { toFun := fun x => kaehlerMap σ (kaehlerMap ρ x)
      map_add' := fun x y => by simp
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, kaehlerMap_smul]
        rfl }
  let f₂ : KaehlerDifferential ℂ A →ₗ[A] KaehlerDifferential ℂ C :=
    { toFun := fun x => kaehlerMap (σ.comp ρ) x
      map_add' := fun x y => by simp
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, kaehlerMap_smul]
        rfl }
  have hEq : f₁ = f₂ := Derivation.liftKaehlerDifferential_unique f₁ f₂ (by
    ext a
    change kaehlerMap σ (kaehlerMap ρ (KaehlerDifferential.D ℂ A a)) =
      kaehlerMap (σ.comp ρ) (KaehlerDifferential.D ℂ A a)
    rw [kaehlerMap_D, kaehlerMap_D, kaehlerMap_D]
    rfl)
  exact LinearMap.congr_fun hEq ω

private lemma evalForm_D {R : Type} [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (f : R) :
    evalForm D (KaehlerDifferential.D ℂ R f) = D f :=
  D.liftKaehlerDifferential_comp_D f

private lemma evalForm_smul {R : Type} [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (a : R) (ω : KaehlerDifferential ℂ R) :
    evalForm D (a • ω) = a * evalForm D ω :=
  map_smul D.liftKaehlerDifferential a ω

private lemma evalForm_kaehlerMap {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (ρ : A →ₐ[ℂ] B)
    (DA : Derivation ℂ A A) (DB : Derivation ℂ B B)
    (hcompat : ∀ f : A, DB (ρ f) = ρ (DA f)) (ω : KaehlerDifferential ℂ A) :
    evalForm DB (kaehlerMap ρ ω) = ρ (evalForm DA ω) := by
  let _ : Algebra A B := ρ.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun r => (ρ.commutes r).symm)
  let f₁ : KaehlerDifferential ℂ A →ₗ[A] B :=
    { toFun := fun x => evalForm DB (kaehlerMap ρ x)
      map_add' := fun x y => by simp [evalForm]
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, kaehlerMap_smul, evalForm_smul]
        rfl }
  let f₂ : KaehlerDifferential ℂ A →ₗ[A] B :=
    { toFun := fun x => ρ (evalForm DA x)
      map_add' := fun x y => by simp [evalForm]
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, evalForm_smul, map_mul]
        rfl }
  have hEq : f₁ = f₂ := Derivation.liftKaehlerDifferential_unique f₁ f₂ (by
    ext a
    change evalForm DB (kaehlerMap ρ (KaehlerDifferential.D ℂ A a)) =
      ρ (evalForm DA (KaehlerDifferential.D ℂ A a))
    rw [kaehlerMap_D, evalForm_D, evalForm_D, hcompat])
  exact LinearMap.congr_fun hEq ω

/-! ## Part 2: Proofs of Parts 1, 2, 3, 4 of `main` -/

private lemma logDeriv_isCocycle {I : Type} (X : CoverData I) (L : LineBundleCocycle X) :
    IsOmega1Cocycle X (logDerivCocycle L) := by
  intro i j k
  simp only [logDerivCocycle, kaehlerMap_smul, kaehlerMap_D]
  set u12 : X.R3 i j k := X.res12 i j k (L.u i j).val
  set v12 : X.R3 i j k := X.res12 i j k (L.u i j).inv
  set u23 : X.R3 i j k := X.res23 i j k (L.u j k).val
  set v23 : X.R3 i j k := X.res23 i j k (L.u j k).inv
  set u13 : X.R3 i j k := X.res13 i j k (L.u i k).val
  set v13 : X.R3 i j k := X.res13 i j k (L.u i k).inv
  have hv12 : v12 * u12 = 1 := by
    change X.res12 i j k (L.u i j).inv * X.res12 i j k (L.u i j).val = 1
    rw [← map_mul, Units.inv_val, map_one]
  have hv23 : v23 * u23 = 1 := by
    change X.res23 i j k (L.u j k).inv * X.res23 i j k (L.u j k).val = 1
    rw [← map_mul, Units.inv_val, map_one]
  have hv13 : v13 * u13 = 1 := by
    change X.res13 i j k (L.u i k).inv * X.res13 i j k (L.u i k).val = 1
    rw [← map_mul, Units.inv_val, map_one]
  have hcoc : u12 * u23 = u13 := L.cocycle i j k
  have hv13_eq : v13 = v12 * v23 := by
    calc v13 = v13 * 1 := (mul_one v13).symm
      _ = v13 * ((u12 * u23) * (v12 * v23)) := by
          congr 1
          calc (1 : X.R3 i j k) = (v12 * u12) * (v23 * u23) := by rw [hv12, hv23, mul_one]
            _ = (u12 * u23) * (v12 * v23) := by ring
      _ = (v13 * u13) * (v12 * v23) := by rw [hcoc]; ring
      _ = v12 * v23 := by rw [hv13, one_mul]
  rw [← hcoc, hv13_eq, (KaehlerDifferential.D ℂ (X.R3 i j k)).leibniz u12 u23, smul_add,
    smul_smul, smul_smul]
  have h1 : v12 * v23 * u12 = v23 := by
    calc v12 * v23 * u12 = (v12 * u12) * v23 := by ring
      _ = v23 := by rw [hv12, one_mul]
  have h2 : v12 * v23 * u23 = v12 := by
    calc v12 * v23 * u23 = v12 * (v23 * u23) := by ring
      _ = v12 := by rw [hv23, mul_one]
  rw [h1, h2]
  abel

private lemma diffCoboundary_eq {I : Type} (X : CoverData I) (L : LineBundleCocycle X)
    (D : GlobalDeriv X) (P : ∀ i : I, DiffOp1 (X.R i)) (i j : I) :
    diffCoboundary L D P i j =
      (X.resR i j ((P j).toLinearMap 1) - X.resL i j ((P i).toLinearMap 1)) -
        cupCocycle D (logDerivCocycle L) i j := by
  simp only [diffCoboundary, mkDiffOp, conjDiffOp, cupCocycle, logDerivCocycle,
    LinearMap.add_apply, LinearMap.comp_apply, lmul_apply, Derivation.coeFn_coe,
    mul_one, Derivation.map_one_eq_zero, add_zero, evalForm_smul, evalForm_D]
  rw [mul_add, mul_left_comm (L.u i j).inv, Units.inv_val, mul_one]
  ring

private lemma diffCoboundary_props {I : Type} (X : CoverData I) (L : LineBundleCocycle X)
    (D : GlobalDeriv X) (P : ∀ i : I, DiffOp1 (X.R i)) (_hP : ∀ i, (P i).symbol = D.der i) :
    IsO1Cocycle X (diffCoboundary L D P) ∧
    CohomEqO X (diffCoboundary L D P) (fun i j => -cupCocycle D (logDerivCocycle L) i j) ∧
    ∀ β : ∀ i : I, KaehlerDifferential ℂ (X.R i),
      CohomEqO X (diffCoboundary L D P) (cupCocycle D (diffExtCocycle L β)) := by
  have hcup_coc : IsO1Cocycle X (cupCocycle D (logDerivCocycle L)) := by
    intro i j k
    simp only [cupCocycle]
    rw [← evalForm_kaehlerMap (X.res23 i j k) (D.der2 j k) (D.der3 i j k) (D.compat23 i j k),
        ← evalForm_kaehlerMap (X.res13 i j k) (D.der2 i k) (D.der3 i j k) (D.compat13 i j k),
        ← evalForm_kaehlerMap (X.res12 i j k) (D.der2 i j) (D.der3 i j k) (D.compat12 i j k)]
    simp only [evalForm, ← map_sub, ← map_add, logDeriv_isCocycle X L i j k, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro i j k
    simp only [diffCoboundary_eq X L D P]
    have hcob :
        X.res23 i j k (X.resR j k ((P k).toLinearMap 1) - X.resL j k ((P j).toLinearMap 1)) -
        X.res13 i j k (X.resR i k ((P k).toLinearMap 1) - X.resL i k ((P i).toLinearMap 1)) +
        X.res12 i j k
          (X.resR i j ((P j).toLinearMap 1) - X.resL i j ((P i).toLinearMap 1)) = 0 := by
      simp only [map_sub, X.compatL, X.compatM, X.compatR]
      abel
    have hcup := hcup_coc i j k
    simp only [map_sub] at hcob ⊢
    linear_combination hcob - hcup
  · refine ⟨fun i => (P i).toLinearMap 1, fun i j => ?_⟩
    dsimp only
    rw [diffCoboundary_eq X L D P]
    ring
  · intro β
    refine ⟨fun i => (P i).toLinearMap 1 - evalForm (D.der i) (β i), fun i j => ?_⟩
    dsimp only
    rw [diffCoboundary_eq X L D P]
    simp only [cupCocycle, diffExtCocycle, map_sub, evalForm]
    have hL : evalForm (D.der2 i j) (kaehlerMap (X.resL i j) (β i)) =
        X.resL i j (evalForm (D.der i) (β i)) :=
      evalForm_kaehlerMap (X.resL i j) (D.der i) (D.der2 i j) (D.compatL i j) (β i)
    have hR : evalForm (D.der2 i j) (kaehlerMap (X.resR i j) (β j)) =
        X.resR i j (evalForm (D.der j) (β j)) :=
      evalForm_kaehlerMap (X.resR i j) (D.der j) (D.der2 i j) (D.compatR i j) (β j)
    simp only [evalForm] at hL hR
    rw [hL, hR]
    ring

private lemma diffOp1_apply_eq {R : Type} [CommRing R] [Algebra ℂ R] (P : DiffOp1 R) (f : R) :
    P.toLinearMap f = f * P.toLinearMap 1 + P.symbol f := by
  have h := P.leibniz f 1
  simpa using h

private lemma diffOp1_ext {R : Type} [CommRing R] [Algebra ℂ R] {P Q : DiffOp1 R}
    (h1 : P.toLinearMap = Q.toLinearMap) (h2 : P.symbol = Q.symbol) : P = Q := by
  cases P
  cases Q
  simp only at h1 h2
  subst h1
  subst h2
  rfl

private lemma duality_props {R : Type} [CommRing R] [Algebra ℂ R] (u : Rˣ) (P : DiffOp1 R)
    (φ : Jet1 R →ₗ[R] R) (f : R) (p : Jet1 R) :
    diffToJetDual P (f, KaehlerDifferential.D ℂ R f) = P.toLinearMap f ∧
    jetDualToDiff (diffToJetDual P) = P ∧
    diffToJetDual (jetDualToDiff φ) = φ ∧
    u.inv * diffToJetDual P (glueJet1 u p) = diffToJetDual (conjDiffOp u P) p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change f * P.toLinearMap 1 + evalForm P.symbol (KaehlerDifferential.D ℂ R f) = P.toLinearMap f
    rw [evalForm_D]
    exact (diffOp1_apply_eq P f).symm
  · apply diffOp1_ext
    · ext x
      simp only [jetDualToDiff, mkDiffOp, LinearMap.add_apply, lmul_apply, Derivation.coeFn_coe,
        compDer_apply, LinearMap.comp_apply, LinearMap.inr_apply]
      change (1 * P.toLinearMap 1 + evalForm P.symbol 0) * x +
        (0 * P.toLinearMap 1 + evalForm P.symbol (KaehlerDifferential.D ℂ R x)) = P.toLinearMap x
      rw [evalForm_D, show evalForm P.symbol 0 = 0 from map_zero _, diffOp1_apply_eq P x]
      ring
    · ext x
      simp only [jetDualToDiff, mkDiffOp, compDer_apply, LinearMap.comp_apply, LinearMap.inr_apply]
      change 0 * P.toLinearMap 1 + evalForm P.symbol (KaehlerDifferential.D ℂ R x) = P.symbol x
      rw [evalForm_D, zero_mul, zero_add]
  · apply LinearMap.ext
    rintro ⟨g, η⟩
    change g * (mkDiffOp (φ (1, 0))
        ((φ.comp (LinearMap.inr R R (KaehlerDifferential ℂ R))).compDer
          (KaehlerDifferential.D ℂ R))).toLinearMap 1 +
      evalForm ((φ.comp (LinearMap.inr R R (KaehlerDifferential ℂ R))).compDer
        (KaehlerDifferential.D ℂ R)) η = φ (g, η)
    have h1 : (mkDiffOp (φ (1, 0))
        ((φ.comp (LinearMap.inr R R (KaehlerDifferential ℂ R))).compDer
          (KaehlerDifferential.D ℂ R))).toLinearMap 1 = φ (1, 0) := by
      simp only [mkDiffOp, LinearMap.add_apply, lmul_apply, Derivation.coeFn_coe, mul_one,
        Derivation.map_one_eq_zero, add_zero]
    rw [h1]
    have hLift :
        ((φ.comp (LinearMap.inr R R (KaehlerDifferential ℂ R))).compDer
          (KaehlerDifferential.D ℂ R)).liftKaehlerDifferential =
        φ.comp (LinearMap.inr R R (KaehlerDifferential ℂ R)) :=
      Derivation.liftKaehlerDifferential_unique _ _ (by
        ext a
        change ((φ.comp (LinearMap.inr R R (KaehlerDifferential ℂ R))).compDer
          (KaehlerDifferential.D ℂ R)).liftKaehlerDifferential (KaehlerDifferential.D ℂ R a) = _
        exact Derivation.liftKaehlerDifferential_comp_D _ a)
    change g * φ (1, 0) + _ = _
    rw [show evalForm ((φ.comp (LinearMap.inr R R (KaehlerDifferential ℂ R))).compDer
      (KaehlerDifferential.D ℂ R)) η = φ (0, η) by
      unfold evalForm
      rw [hLift]
      rfl]
    have hfst : g * φ (1, 0) = φ (g, 0) := by
      simpa [smul_eq_mul] using (map_smul φ g (1, (0 : KaehlerDifferential ℂ R))).symm
    rw [hfst, ← map_add]
    congr 1
    ext <;> simp
  · change u.inv * (u.val * p.1 * P.toLinearMap 1 +
        evalForm P.symbol (u.val • p.2 + p.1 • KaehlerDifferential.D ℂ R u.val)) =
      p.1 * (u.inv * P.toLinearMap (u.val * 1)) + evalForm P.symbol p.2
    rw [mul_one, diffOp1_apply_eq P u.val]
    simp only [evalForm, map_add, map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    have huv : u.inv * u.val = 1 := u.inv_val
    calc u.inv *
            (u.val * p.1 * P.toLinearMap 1 +
              (u.val * P.symbol.liftKaehlerDifferential p.2 + p.1 * P.symbol u.val))
        = (u.inv * u.val) * (p.1 * P.toLinearMap 1 +
            P.symbol.liftKaehlerDifferential p.2) +
            p.1 * (u.inv * P.symbol u.val) := by ring
      _ = p.1 * P.toLinearMap 1 + P.symbol.liftKaehlerDifferential p.2 +
            p.1 * (u.inv * P.symbol u.val) := by rw [huv, one_mul]
      _ = p.1 * ((u.inv * u.val) * P.toLinearMap 1 +
            u.inv * P.symbol u.val) +
            P.symbol.liftKaehlerDifferential p.2 := by rw [huv, one_mul]; ring
      _ = p.1 * (u.inv * (u.val * P.toLinearMap 1 + P.symbol u.val)) +
            P.symbol.liftKaehlerDifferential p.2 := by ring

private lemma jetExtCocycle_eq {I : Type} (X : CoverData I) (L : LineBundleCocycle X)
    (α : ∀ i : I, X.R i →ₗ[X.R i] Jet1 (X.R i)) (i j : I) :
    jetExtCocycle L α i j =
      (kaehlerMap (X.resR i j) (α j 1).2 - kaehlerMap (X.resL i j) (α i 1).2) +
        logDerivCocycle L i j := by
  change kaehlerMap (X.resR i j) (α j 1).2 -
      ((L.u i j).inv • ((L.u i j).val • kaehlerMap (X.resL i j) (α i 1).2) +
        (L.u i j).val • KaehlerDifferential.D ℂ (X.R2 i j) (L.u i j).inv) =
    (kaehlerMap (X.resR i j) (α j 1).2 - kaehlerMap (X.resL i j) (α i 1).2) +
      (L.u i j).inv • KaehlerDifferential.D ℂ (X.R2 i j) (L.u i j).val
  rw [smul_smul, Units.inv_val, one_smul]
  have hleib :
      (L.u i j).val • KaehlerDifferential.D ℂ (X.R2 i j) (L.u i j).inv +
      (L.u i j).inv • KaehlerDifferential.D ℂ (X.R2 i j) (L.u i j).val = 0 := by
    have h := (KaehlerDifferential.D ℂ (X.R2 i j)).leibniz (L.u i j).val (L.u i j).inv
    rw [Units.val_inv, Derivation.map_one_eq_zero] at h
    exact h.symm
  have hneg :
      (L.u i j).val • KaehlerDifferential.D ℂ (X.R2 i j) (L.u i j).inv =
      -((L.u i j).inv • KaehlerDifferential.D ℂ (X.R2 i j) (L.u i j).val) :=
    eq_neg_of_add_eq_zero_left hleib
  rw [hneg]
  abel

private lemma jet_and_dual_props {I : Type} (X : CoverData I) (L : LineBundleCocycle X)
    (α : ∀ i : I, X.R i →ₗ[X.R i] Jet1 (X.R i))
    (hα : ∀ i (f : X.R i), (α i f).1 = f) :
    IsOmega1Cocycle X (jetExtCocycle L α) ∧
    CohomEqOmega X (jetExtCocycle L α) (logDerivCocycle L) ∧
    CohomEqOmega X (diffExtCocycle L (fun i => -(α i 1).2))
      (fun i j => -jetExtCocycle L α i j) ∧
    (∀ i (d : Derivation ℂ (X.R i) (X.R i)) (f : X.R i) (η : KaehlerDifferential ℂ (X.R i)),
      diffToJetDual (mkDiffOp (evalForm d (-(α i 1).2)) d) (α i f) = 0 ∧
      diffToJetDual (mkDiffOp (evalForm d (-(α i 1).2)) d) (0, η) = evalForm d η) ∧
    (∀ i j (d : Derivation ℂ (X.R2 i j) (X.R2 i j)),
      (mkDiffOp (evalForm d (kaehlerMap (X.resR i j) (-(α j 1).2))) d).toLinearMap 1 -
        (conjDiffOp (L.u i j)
          (mkDiffOp (evalForm d (kaehlerMap (X.resL i j) (-(α i 1).2))) d)).toLinearMap 1 =
        evalForm d (diffExtCocycle L (fun k => -(α k 1).2) i j)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j k
    simp only [jetExtCocycle_eq X L α, map_add, map_sub]
    have hcob :
        kaehlerMap (X.res23 i j k)
          (kaehlerMap (X.resR j k) (α k 1).2 - kaehlerMap (X.resL j k) (α j 1).2) -
        kaehlerMap (X.res13 i j k)
          (kaehlerMap (X.resR i k) (α k 1).2 - kaehlerMap (X.resL i k) (α i 1).2) +
        kaehlerMap (X.res12 i j k)
          (kaehlerMap (X.resR i j) (α j 1).2 - kaehlerMap (X.resL i j) (α i 1).2) = 0 := by
      simp only [map_sub, kaehlerMap_comp]
      have hL : (X.res12 i j k).comp (X.resL i j) = (X.res13 i j k).comp (X.resL i k) :=
        AlgHom.ext (X.compatL i j k)
      have hM : (X.res12 i j k).comp (X.resR i j) = (X.res23 i j k).comp (X.resL j k) :=
        AlgHom.ext (X.compatM i j k)
      have hR : (X.res23 i j k).comp (X.resR j k) = (X.res13 i j k).comp (X.resR i k) :=
        AlgHom.ext (X.compatR i j k)
      rw [hL, hM, hR]
      abel
    have hlog := logDeriv_isCocycle X L i j k
    simp only [map_sub] at hcob
    rw [show kaehlerMap (X.res23 i j k) (kaehlerMap (X.resR j k) (α k 1).2) -
          kaehlerMap (X.res23 i j k) (kaehlerMap (X.resL j k) (α j 1).2) +
          kaehlerMap (X.res23 i j k) (logDerivCocycle L j k) -
        (kaehlerMap (X.res13 i j k) (kaehlerMap (X.resR i k) (α k 1).2) -
          kaehlerMap (X.res13 i j k) (kaehlerMap (X.resL i k) (α i 1).2) +
          kaehlerMap (X.res13 i j k) (logDerivCocycle L i k)) +
        (kaehlerMap (X.res12 i j k) (kaehlerMap (X.resR i j) (α j 1).2) -
          kaehlerMap (X.res12 i j k) (kaehlerMap (X.resL i j) (α i 1).2) +
          kaehlerMap (X.res12 i j k) (logDerivCocycle L i j)) =
        (kaehlerMap (X.res23 i j k) (kaehlerMap (X.resR j k) (α k 1).2) -
          kaehlerMap (X.res23 i j k) (kaehlerMap (X.resL j k) (α j 1).2) -
          (kaehlerMap (X.res13 i j k) (kaehlerMap (X.resR i k) (α k 1).2) -
            kaehlerMap (X.res13 i j k) (kaehlerMap (X.resL i k) (α i 1).2)) +
          (kaehlerMap (X.res12 i j k) (kaehlerMap (X.resR i j) (α j 1).2) -
            kaehlerMap (X.res12 i j k) (kaehlerMap (X.resL i j) (α i 1).2))) +
        (kaehlerMap (X.res23 i j k) (logDerivCocycle L j k) -
          kaehlerMap (X.res13 i j k) (logDerivCocycle L i k) +
          kaehlerMap (X.res12 i j k) (logDerivCocycle L i j)) by abel]
    rw [hcob, hlog, add_zero]
  · refine ⟨fun i => (α i 1).2, fun i j => ?_⟩
    dsimp only
    rw [jetExtCocycle_eq X L α]
    abel
  · refine ⟨fun _ => 0, fun i j => ?_⟩
    dsimp only
    simp only [diffExtCocycle, jetExtCocycle_eq X L α, map_neg, map_zero, sub_self]
    abel
  · intro i d f η
    constructor
    · have hαf : α i f = f • α i 1 := by
        simpa [smul_eq_mul, mul_one] using map_smul (α i) f 1
      have h1 : (α i f).1 = f := hα i f
      have h2 : (α i f).2 = f • (α i 1).2 := by
        rw [hαf]
        rfl
      change (α i f).1 * (evalForm d (-(α i 1).2) * 1 + d 1) + evalForm d (α i f).2 = 0
      rw [h1, h2, mul_one, Derivation.map_one_eq_zero, add_zero]
      simp only [evalForm, map_neg, map_smul, smul_eq_mul]
      ring
    · change 0 * _ + evalForm d η = evalForm d η
      rw [zero_mul, zero_add]
  · intro i j d
    simp only [mkDiffOp, conjDiffOp, diffExtCocycle, logDerivCocycle, LinearMap.add_apply,
      LinearMap.comp_apply, lmul_apply, Derivation.coeFn_coe, mul_one, Derivation.map_one_eq_zero,
      add_zero, evalForm, map_sub, map_smul, Derivation.liftKaehlerDifferential_comp_D,
      smul_eq_mul]
    rw [mul_add, mul_left_comm (L.u i j).inv, Units.inv_val, mul_one]
    ring

/-! ## Part 3: Non-degeneracy Witness on the Elliptic Curve `E : y² = x³ - x` over `ℂ` -/

private noncomputable def P3Poly : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.X

private noncomputable def P3 : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly

private lemma P3Poly_ne_zero : P3Poly ≠ 0 := by
  intro h
  have h2 := congrArg (Polynomial.eval (2 : ℂ)) h
  simp [P3Poly] at h2
  norm_num at h2

private lemma P3Poly_natDegree : P3Poly.natDegree = 3 := by
  have h1 : (Polynomial.X ^ 3 : Polynomial ℂ).natDegree = 3 := Polynomial.natDegree_X_pow 3
  have h2 : (Polynomial.X : Polynomial ℂ).natDegree = 1 := Polynomial.natDegree_X
  rw [P3Poly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact h1
  · rw [h1, h2]; omega

private lemma P3_ne_zero : P3 ≠ 0 := by
  intro h
  exact P3Poly_ne_zero ((RatFunc.algebraMap_injective ℂ) (by simpa [P3] using h))

private lemma P3_intDegree : P3.intDegree = 3 := by
  rw [P3, RatFunc.intDegree_polynomial, P3Poly_natDegree]
  rfl

private lemma P3Poly_deriv : P3Poly.derivative = Polynomial.C 3 * Polynomial.X ^ 2 - 1 := by
  simp only [P3Poly, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X, Nat.cast_ofNat]

/-- Formal derivative on `RatFunc ℂ` defined via the quotient rule on reduced representatives. -/
private noncomputable def ratDerivFun (x : RatFunc ℂ) : RatFunc ℂ :=
  (algebraMap (Polynomial ℂ) (RatFunc ℂ) x.num.derivative *
      algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom -
    algebraMap (Polynomial ℂ) (RatFunc ℂ) x.num *
      algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom.derivative) /
    (algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom) ^ 2

private lemma algebraMap_poly_ne_zero {q : Polynomial ℂ} (hq : q ≠ 0) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 := by
  intro h
  exact hq ((RatFunc.algebraMap_injective ℂ) (by simpa using h))

private lemma ratDerivFun_div (p q : Polynomial ℂ) (hq : q ≠ 0) :
    ratDerivFun (algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q) =
    (algebraMap (Polynomial ℂ) (RatFunc ℂ) p.derivative *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q -
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q.derivative) /
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) q) ^ 2 := by
  set x : RatFunc ℂ :=
    algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q
  have hqd : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 := algebraMap_poly_ne_zero hq
  have hxd : algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom ≠ 0 :=
    algebraMap_poly_ne_zero x.denom_ne_zero
  have hcrossR :
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (x.num * q) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (p * x.denom) := by
    rw [map_mul, map_mul]
    have hx : algebraMap (Polynomial ℂ) (RatFunc ℂ) x.num /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q := RatFunc.num_div_denom x
    exact (div_eq_div_iff hxd hqd).mp hx
  have hcross : x.num * q = p * x.denom := RatFunc.algebraMap_injective ℂ hcrossR
  have hderiv :
      x.num.derivative * q + x.num * q.derivative =
      p.derivative * x.denom + p * x.denom.derivative := by
    have h := congrArg Polynomial.derivative hcross
    simpa [Polynomial.derivative_mul] using h
  have hderivR :
      algebraMap (Polynomial ℂ) (RatFunc ℂ) x.num.derivative *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) q +
        algebraMap (Polynomial ℂ) (RatFunc ℂ) x.num *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) q.derivative =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p.derivative *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom +
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom.derivative := by
    have h := congrArg (algebraMap (Polynomial ℂ) (RatFunc ℂ)) hderiv
    simpa [map_add, map_mul] using h
  have hcrossR' :
      algebraMap (Polynomial ℂ) (RatFunc ℂ) x.num * algebraMap (Polynomial ℂ) (RatFunc ℂ) q =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p * algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom := by
    simpa [map_mul] using hcrossR
  rw [ratDerivFun]
  rw [div_eq_div_iff (pow_ne_zero 2 hxd) (pow_ne_zero 2 hqd)]
  linear_combination
    algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom *
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q * hderivR -
    algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom.derivative *
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q * hcrossR' -
    algebraMap (Polynomial ℂ) (RatFunc ℂ) q.derivative *
      algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom * hcrossR'

private lemma ratDerivFun_add (x y : RatFunc ℂ) :
    ratDerivFun (x + y) = ratDerivFun x + ratDerivFun y := by
  set p₁ := x.num
  set q₁ := x.denom
  set p₂ := y.num
  set q₂ := y.denom
  have hq₁ : q₁ ≠ 0 := x.denom_ne_zero
  have hq₂ : q₂ ≠ 0 := y.denom_ne_zero
  have hx : x = algebraMap (Polynomial ℂ) (RatFunc ℂ) p₁ /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁ := (RatFunc.num_div_denom x).symm
  have hy : y = algebraMap (Polynomial ℂ) (RatFunc ℂ) p₂ /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q₂ := (RatFunc.num_div_denom y).symm
  have hxd := algebraMap_poly_ne_zero hq₁
  have hyd := algebraMap_poly_ne_zero hq₂
  have hxy : x + y =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (p₁ * q₂ + p₂ * q₁) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (q₁ * q₂) := by
    rw [hx, hy, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hxd hyd]
    ring
  rw [hxy, ratDerivFun_div _ _ (mul_ne_zero hq₁ hq₂)]
  simp only [ratDerivFun, map_add, Polynomial.derivative_mul, map_mul]
  change _ =
    (algebraMap (Polynomial ℂ) (RatFunc ℂ) p₁.derivative *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁ -
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p₁ *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁.derivative) /
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁) ^ 2 +
    (algebraMap (Polynomial ℂ) (RatFunc ℂ) p₂.derivative *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q₂ -
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p₂ *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q₂.derivative) /
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) q₂) ^ 2
  rw [div_add_div _ _ (pow_ne_zero 2 hxd) (pow_ne_zero 2 hyd),
    div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hxd hyd))
      (mul_ne_zero (pow_ne_zero 2 hxd) (pow_ne_zero 2 hyd))]
  ring

private lemma ratDerivFun_smul (c : ℂ) (x : RatFunc ℂ) :
    ratDerivFun (c • x) = c • ratDerivFun x := by
  set p₁ := x.num
  set q₁ := x.denom
  have hq₁ : q₁ ≠ 0 := x.denom_ne_zero
  have hx : x = algebraMap (Polynomial ℂ) (RatFunc ℂ) p₁ /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁ := (RatFunc.num_div_denom x).symm
  have hxd := algebraMap_poly_ne_zero hq₁
  have hC : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) = RatFunc.C c := rfl
  have hcx : c • x =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c * p₁) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁ := by
    rw [Algebra.smul_def, RatFunc.algebraMap_eq_C, hx, map_mul, hC, mul_div_assoc]
  rw [hcx, ratDerivFun_div _ _ hq₁]
  simp only [Algebra.smul_def, RatFunc.algebraMap_eq_C, Polynomial.derivative_C_mul, map_mul, hC]
  change _ = RatFunc.C c *
    ((algebraMap (Polynomial ℂ) (RatFunc ℂ) p₁.derivative *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁ -
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p₁ *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁.derivative) /
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁) ^ 2)
  rw [← mul_div_assoc]
  congr 1
  ring

private lemma ratDerivFun_one : ratDerivFun 1 = 0 := by
  have h1 : (1 : RatFunc ℂ) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 / algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 := by
    simp
  rw [h1, ratDerivFun_div 1 1 one_ne_zero]
  simp

private lemma ratDerivFun_mul (x y : RatFunc ℂ) :
    ratDerivFun (x * y) = x * ratDerivFun y + y * ratDerivFun x := by
  set p₁ := x.num
  set q₁ := x.denom
  set p₂ := y.num
  set q₂ := y.denom
  have hq₁ : q₁ ≠ 0 := x.denom_ne_zero
  have hq₂ : q₂ ≠ 0 := y.denom_ne_zero
  have hx : x = algebraMap (Polynomial ℂ) (RatFunc ℂ) p₁ /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁ := (RatFunc.num_div_denom x).symm
  have hy : y = algebraMap (Polynomial ℂ) (RatFunc ℂ) p₂ /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q₂ := (RatFunc.num_div_denom y).symm
  have hxd := algebraMap_poly_ne_zero hq₁
  have hyd := algebraMap_poly_ne_zero hq₂
  have hxy : x * y =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (p₁ * p₂) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (q₁ * q₂) := by
    rw [hx, hy, map_mul, map_mul, div_mul_div_comm]
  rw [hxy, ratDerivFun_div _ _ (mul_ne_zero hq₁ hq₂)]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  change _ = x *
    ((algebraMap (Polynomial ℂ) (RatFunc ℂ) p₂.derivative *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q₂ -
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p₂ *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q₂.derivative) /
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) q₂) ^ 2) +
    y *
    ((algebraMap (Polynomial ℂ) (RatFunc ℂ) p₁.derivative *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁ -
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p₁ *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁.derivative) /
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁) ^ 2)
  rw [hx, hy, div_mul_div_comm, div_mul_div_comm,
    div_add_div _ _ (mul_ne_zero hxd (pow_ne_zero 2 hyd)) (mul_ne_zero hyd (pow_ne_zero 2 hxd)),
    div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hxd hyd))
      (mul_ne_zero (mul_ne_zero hxd (pow_ne_zero 2 hyd)) (mul_ne_zero hyd (pow_ne_zero 2 hxd)))]
  ring

private noncomputable def ratDeriv : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ) where
  toFun := ratDerivFun
  map_add' := ratDerivFun_add
  map_smul' := ratDerivFun_smul
  map_one_eq_zero' := ratDerivFun_one
  leibniz' x y := by
    change ratDerivFun (x * y) = x * ratDerivFun y + y * ratDerivFun x
    exact ratDerivFun_mul x y

private lemma ratDeriv_poly (p : Polynomial ℂ) :
    ratDeriv (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p.derivative := by
  have hp : algebraMap (Polynomial ℂ) (RatFunc ℂ) p =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 := by
    simp
  change ratDerivFun _ = _
  rw [hp, ratDerivFun_div p 1 one_ne_zero]
  simp

private lemma ratDeriv_C (c : ℂ) : ratDeriv (RatFunc.C c) = 0 := by
  have h : RatFunc.C c = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) := rfl
  rw [h, ratDeriv_poly, Polynomial.derivative_C, map_zero]

private lemma ratDeriv_X : ratDeriv (RatFunc.X : RatFunc ℂ) = 1 := by
  have h : (RatFunc.X : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X := rfl
  rw [h, ratDeriv_poly, Polynomial.derivative_X, map_one]

private lemma ratDeriv_P3 :
    ratDeriv P3 = algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative :=
  ratDeriv_poly P3Poly

private lemma ratDeriv_intDegree_le_sub_one {x : RatFunc ℂ} (hdx : ratDeriv x ≠ 0) :
    (ratDeriv x).intDegree ≤ x.intDegree - 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hdx
    exact hdx rfl
  set p := x.num
  set q := x.denom
  have hp : p ≠ 0 := RatFunc.num_ne_zero hx
  have hq : q ≠ 0 := x.denom_ne_zero
  set r : Polynomial ℂ := p.derivative * q - p * q.derivative
  have hEq : ratDeriv x =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) r /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (q ^ 2) := by
    change ratDerivFun x = _
    simp [ratDerivFun, r, p, q, map_sub, map_mul, map_pow]
  have hr : r ≠ 0 := by
    intro h0
    rw [hEq, h0, map_zero, zero_div] at hdx
    exact hdx rfl
  have hdeg : (ratDeriv x).intDegree = (r.natDegree : ℤ) - ((q ^ 2).natDegree : ℤ) := by
    rw [hEq, RatFunc.intDegree_div (algebraMap_poly_ne_zero hr)
      (algebraMap_poly_ne_zero (pow_ne_zero 2 hq)),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  have hq2 : ((q ^ 2).natDegree : ℤ) = 2 * (q.natDegree : ℤ) := by
    rw [Polynomial.natDegree_pow]
    push_cast
    ring
  have hterm1 : ((p.derivative * q).natDegree : ℤ) ≤ (p.natDegree : ℤ) + q.natDegree - 1 := by
    by_cases hpd : p.derivative = 0
    · simp only [hpd, zero_mul, Polynomial.natDegree_zero, Int.ofNat_zero]
      by_cases h0 : p.natDegree = 0
      · have hqd_ne : q.derivative ≠ 0 := by
          intro hqd
          apply hr
          simp [r, hpd, hqd]
        have hqpos : 1 ≤ q.natDegree := by
          by_contra hlt
          have hq0 : q.natDegree = 0 := by omega
          rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, Polynomial.derivative_C] at hqd_ne
          exact hqd_ne rfl
        omega
      · omega
    · have hppos : 1 ≤ p.natDegree := by
        by_contra hlt
        have hp0 : p.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.derivative_C] at hpd
        exact hpd rfl
      rw [Polynomial.natDegree_mul hpd hq]
      have hle := Polynomial.natDegree_derivative_le p
      omega
  have hterm2 : ((p * q.derivative).natDegree : ℤ) ≤ (p.natDegree : ℤ) + q.natDegree - 1 := by
    by_cases hqd : q.derivative = 0
    · simp only [hqd, mul_zero, Polynomial.natDegree_zero, Int.ofNat_zero]
      have hpd_ne : p.derivative ≠ 0 := by
        intro hpd
        apply hr
        simp [r, hpd, hqd]
      have hppos : 1 ≤ p.natDegree := by
        by_contra hlt
        have hp0 : p.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.derivative_C] at hpd_ne
        exact hpd_ne rfl
      omega
    · have hqpos : 1 ≤ q.natDegree := by
        by_contra hlt
        have hq0 : q.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, Polynomial.derivative_C] at hqd
        exact hqd rfl
      rw [Polynomial.natDegree_mul hp hqd]
      have hle := Polynomial.natDegree_derivative_le q
      omega
  have hrle : (r.natDegree : ℤ) ≤ (p.natDegree : ℤ) + q.natDegree - 1 := by
    have hsub := Polynomial.natDegree_sub_le (p.derivative * q) (p * q.derivative)
    have hmax : (r.natDegree : ℤ) ≤
        max ((p.derivative * q).natDegree : ℤ) ((p * q.derivative).natDegree : ℤ) := by
      exact_mod_cast hsub
    exact le_trans hmax (max_le hterm1 hterm2)
  rw [hdeg, hq2, RatFunc.intDegree]
  change (r.natDegree : ℤ) - 2 * (q.natDegree : ℤ) ≤ (p.natDegree : ℤ) - (q.natDegree : ℤ) - 1
  omega

private lemma ratDeriv_intDegree_le_neg_two {x : RatFunc ℂ}
    (hx : x = 0 ∨ x.intDegree ≤ 0) (hdx : ratDeriv x ≠ 0) :
    (ratDeriv x).intDegree ≤ -2 := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hdx
    exact hdx rfl
  have hle0 : x.intDegree ≤ 0 := hx.resolve_left hx0
  by_cases hlt : x.intDegree ≤ -1
  · have h := ratDeriv_intDegree_le_sub_one hdx
    omega
  · have heq0 : x.intDegree = 0 := by omega
    have hnd : x.num.natDegree = x.denom.natDegree := by
      rw [RatFunc.intDegree] at heq0
      omega
    set d := x.denom.natDegree
    have hd_pos : 1 ≤ d := by
      by_contra hlt1
      have hd0 : d = 0 := by omega
      have hn0 : x.num.natDegree = 0 := by omega
      have h0 : ratDeriv x = 0 := by
        change ratDerivFun x = 0
        rw [ratDerivFun, Polynomial.eq_C_of_natDegree_eq_zero hn0,
          Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C,
          Polynomial.derivative_C]
        simp
      exact hdx h0
    set p := x.num
    set q := x.denom
    set c : ℂ := p.leadingCoeff / q.leadingCoeff
    set y : RatFunc ℂ := x - RatFunc.C c
    have hdy : ratDeriv y = ratDeriv x := by
      simp [y, map_sub, ratDeriv_C]
    have hy_ne : y ≠ 0 := by
      intro hy0
      rw [← hdy, hy0, map_zero] at hdx
      exact hdx rfl
    set s : Polynomial ℂ := p - Polynomial.C c * q
    have hy_eq : y = algebraMap (Polynomial ℂ) (RatFunc ℂ) s /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q := by
      have hx' : x = algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) q := (RatFunc.num_div_denom x).symm
      have hxd : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 :=
        algebraMap_poly_ne_zero x.denom_ne_zero
      have hC : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) = RatFunc.C c := rfl
      simp only [y, s, map_sub, map_mul, hC]
      rw [hx']
      field_simp [hxd]
    have hs_ne : s ≠ 0 := by
      intro hs0
      rw [hy_eq, hs0, map_zero, zero_div] at hy_ne
      exact hy_ne rfl
    have hs_coeff_d : s.coeff d = 0 := by
      have hdl : q.leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr x.denom_ne_zero
      simp only [s, Polynomial.coeff_sub, Polynomial.coeff_C_mul, c]
      have h1 : p.coeff d = p.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hnd]
      have h2 : q.coeff d = q.leadingCoeff := rfl
      rw [h1, h2, div_mul_cancel₀ _ hdl, sub_self]
    have hs_le : s.natDegree ≤ d := by
      have h1 := Polynomial.natDegree_sub_le p (Polynomial.C c * q)
      have h2 : (Polynomial.C c * q).natDegree ≤ d :=
        le_trans (Polynomial.natDegree_C_mul_le c q) le_rfl
      have h3 : p.natDegree ≤ d := le_of_eq hnd
      exact le_trans h1 (max_le h3 h2)
    have hs_lt : s.natDegree < d := by
      apply lt_of_le_of_ne hs_le
      intro hEq
      have hlc : s.leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, hEq, hs_coeff_d]
      exact hs_ne (Polynomial.leadingCoeff_eq_zero.mp hlc)
    have hy_deg : y.intDegree ≤ -1 := by
      rw [hy_eq, RatFunc.intDegree_div (algebraMap_poly_ne_zero hs_ne)
        (algebraMap_poly_ne_zero x.denom_ne_zero),
        RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
      change (s.natDegree : ℤ) - (d : ℤ) ≤ -1
      omega
    have h := ratDeriv_intDegree_le_sub_one (by rw [hdy]; exact hdx)
    rw [hdy] at h
    omega

/-- Function field `K(E) = ℂ(x)[y]/(y² - (x³ - x))` of the elliptic curve `E : y² = x³ - x`. -/
private structure KE where
  a : RatFunc ℂ
  b : RatFunc ℂ

private lemma KE.ext {x y : KE} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x
  cases y
  simp_all

private noncomputable instance : CommRing KE where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.a + y.a, x.b + y.b⟩
  neg x := ⟨-x.a, -x.b⟩
  sub x y := ⟨x.a - y.a, x.b - y.b⟩
  mul x y := ⟨x.a * y.a + P3 * x.b * y.b, x.a * y.b + x.b * y.a⟩
  nsmul n x := ⟨n • x.a, n • x.b⟩
  zsmul z x := ⟨z • x.a, z • x.b⟩
  natCast n := ⟨n, 0⟩
  intCast z := ⟨z, 0⟩
  add_assoc x y z := KE.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := KE.ext (zero_add _) (zero_add _)
  add_zero x := KE.ext (add_zero _) (add_zero _)
  add_comm x y := KE.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel x := KE.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := KE.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero x := KE.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := KE.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' x := KE.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := KE.ext
    (by
      change (↑(n + 1) : ℤ) • x.a = (↑n : ℤ) • x.a + x.a
      rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    (by
      change (↑(n + 1) : ℤ) • x.b = (↑n : ℤ) • x.b + x.b
      rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := KE.ext
    (by
      change Int.negSucc n • x.a = -((↑(n + 1) : ℤ) • x.a)
      rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
    (by
      change Int.negSucc n • x.b = -((↑(n + 1) : ℤ) • x.b)
      rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  mul_assoc x y z := KE.ext
    (by change (x.a * y.a + P3 * x.b * y.b) * z.a + P3 * (x.a * y.b + x.b * y.a) * z.b =
          x.a * (y.a * z.a + P3 * y.b * z.b) + P3 * x.b * (y.a * z.b + y.b * z.a); ring)
    (by change (x.a * y.a + P3 * x.b * y.b) * z.b + (x.a * y.b + x.b * y.a) * z.a =
          x.a * (y.a * z.b + y.b * z.a) + x.b * (y.a * z.a + P3 * y.b * z.b); ring)
  one_mul x := KE.ext
    (by change 1 * x.a + P3 * 0 * x.b = x.a; ring)
    (by change 1 * x.b + 0 * x.a = x.b; ring)
  mul_one x := KE.ext
    (by change x.a * 1 + P3 * x.b * 0 = x.a; ring)
    (by change x.a * 0 + x.b * 1 = x.b; ring)
  left_distrib x y z := KE.ext
    (by change x.a * (y.a + z.a) + P3 * x.b * (y.b + z.b) =
          (x.a * y.a + P3 * x.b * y.b) + (x.a * z.a + P3 * x.b * z.b); ring)
    (by change x.a * (y.b + z.b) + x.b * (y.a + z.a) =
          (x.a * y.b + x.b * y.a) + (x.a * z.b + x.b * z.a); ring)
  right_distrib x y z := KE.ext
    (by change (x.a + y.a) * z.a + P3 * (x.b + y.b) * z.b =
          (x.a * z.a + P3 * x.b * z.b) + (y.a * z.a + P3 * y.b * z.b); ring)
    (by change (x.a + y.a) * z.b + (x.b + y.b) * z.a =
          (x.a * z.b + x.b * z.a) + (y.a * z.b + y.b * z.a); ring)
  zero_mul x := KE.ext
    (by change 0 * x.a + P3 * 0 * x.b = 0; ring)
    (by change 0 * x.b + 0 * x.a = 0; ring)
  mul_zero x := KE.ext
    (by change x.a * 0 + P3 * x.b * 0 = 0; ring)
    (by change x.a * 0 + x.b * 0 = 0; ring)
  mul_comm x y := KE.ext
    (by change x.a * y.a + P3 * x.b * y.b = y.a * x.a + P3 * y.b * x.b; ring)
    (by change x.a * y.b + x.b * y.a = y.a * x.b + y.b * x.a; ring)
  natCast_zero := KE.ext Nat.cast_zero rfl
  natCast_succ n := KE.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := KE.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := KE.ext (Int.cast_negSucc n) neg_zero.symm

private noncomputable instance : Algebra ℂ KE where
  smul c x := ⟨RatFunc.C c * x.a, RatFunc.C c * x.b⟩
  algebraMap :=
    { toFun := fun c => ⟨RatFunc.C c, 0⟩
      map_one' := KE.ext (map_one RatFunc.C) rfl
      map_mul' := fun c d => KE.ext
        (by change RatFunc.C (c * d) = RatFunc.C c * RatFunc.C d + P3 * 0 * 0
            rw [map_mul]; ring)
        (by change (0 : RatFunc ℂ) = RatFunc.C c * 0 + 0 * RatFunc.C d; ring)
      map_zero' := KE.ext (map_zero RatFunc.C) rfl
      map_add' := fun c d => KE.ext (map_add RatFunc.C c d) (add_zero 0).symm }
  commutes' c x := KE.ext
    (by change RatFunc.C c * x.a + P3 * 0 * x.b = x.a * RatFunc.C c + P3 * x.b * 0; ring)
    (by change RatFunc.C c * x.b + 0 * x.a = x.a * 0 + x.b * RatFunc.C c; ring)
  smul_def' c x := KE.ext
    (by change RatFunc.C c * x.a = RatFunc.C c * x.a + P3 * 0 * x.b; ring)
    (by change RatFunc.C c * x.b = RatFunc.C c * x.b + 0 * x.a; ring)

/-- Global invariant vector field `D = 2y ∂_x + (3x² - 1) ∂_y` on `E : y² = x³ - x`. -/
private noncomputable def D_KE : Derivation ℂ KE KE where
  toFun x :=
    ⟨2 * P3 * ratDeriv x.b +
        algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative * x.b,
      2 * ratDeriv x.a⟩
  map_add' x y := KE.ext
    (by change 2 * P3 * ratDeriv (x.b + y.b) +
            algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative * (x.b + y.b) =
          (2 * P3 * ratDeriv x.b +
            algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative * x.b) +
          (2 * P3 * ratDeriv y.b +
            algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative * y.b)
        rw [map_add]; ring)
    (by change 2 * ratDeriv (x.a + y.a) = 2 * ratDeriv x.a + 2 * ratDeriv y.a
        rw [map_add, mul_add])
  map_smul' c x := by
    have hsmul : ∀ z : RatFunc ℂ, ratDeriv (RatFunc.C c * z) = RatFunc.C c * ratDeriv z := by
      intro z
      rw [ratDeriv.leibniz, ratDeriv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    apply KE.ext
    · change 2 * P3 * ratDeriv (RatFunc.C c * x.b) +
          algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative * (RatFunc.C c * x.b) =
        RatFunc.C c * (2 * P3 * ratDeriv x.b +
          algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative * x.b)
      rw [hsmul]
      ring
    · change 2 * ratDeriv (RatFunc.C c * x.a) = RatFunc.C c * (2 * ratDeriv x.a)
      rw [hsmul]
      ring
  map_one_eq_zero' := KE.ext
    (by change 2 * P3 * ratDeriv 0 +
          algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative * 0 = 0; simp)
    (by change 2 * ratDeriv 1 = 0; simp)
  leibniz' x y := by
    apply KE.ext
    · change 2 * P3 * ratDeriv (x.a * y.b + x.b * y.a) +
          algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative * (x.a * y.b + x.b * y.a) =
          (x.a * (2 * P3 * ratDeriv y.b +
              algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative * y.b) +
            P3 * x.b * (2 * ratDeriv y.a)) +
          (y.a * (2 * P3 * ratDeriv x.b +
              algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative * x.b) +
            P3 * y.b * (2 * ratDeriv x.a))
      simp only [map_add, ratDeriv.leibniz, smul_eq_mul]
      ring
    · change 2 * ratDeriv (x.a * y.a + P3 * x.b * y.b) =
          (x.a * (2 * ratDeriv y.a) +
            x.b * (2 * P3 * ratDeriv y.b +
              algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative * y.b)) +
          (y.a * (2 * ratDeriv x.a) +
            y.b * (2 * P3 * ratDeriv x.b +
              algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative * x.b))
      simp only [map_add, ratDeriv.leibniz, ratDeriv_P3, smul_eq_mul]
      ring

private lemma intDegree_add_bound' {x y : RatFunc ℂ} {k : ℤ}
    (hx : x = 0 ∨ x.intDegree ≤ k) (hy : y = 0 ∨ y.intDegree ≤ k) :
    x + y = 0 ∨ (x + y).intDegree ≤ k := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · by_cases hy0 : y = 0
    · rw [hy0, add_zero] at hxy ⊢
      exact Or.inr (hx.resolve_left hxy)
    · by_cases hx0 : x = 0
      · rw [hx0, zero_add] at hxy ⊢
        exact Or.inr (hy.resolve_left hxy)
      · exact Or.inr (le_trans (RatFunc.intDegree_add_le hy0 hxy)
          (max_le (hx.resolve_left hx0) (hy.resolve_left hy0)))

private lemma intDegree_mul_bound {x y : RatFunc ℂ} {k l : ℤ}
    (hx : x = 0 ∨ x.intDegree ≤ k) (hy : y = 0 ∨ y.intDegree ≤ l) :
    x * y = 0 ∨ (x * y).intDegree ≤ k + l := by
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  · by_cases hy0 : y = 0
    · exact Or.inl (by simp [hy0])
    · right
      rw [RatFunc.intDegree_mul hx0 hy0]
      exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0)

/-- Chart 0: `𝒪_E(U_0) = ℂ[x, y]/(y² - x³ + x)`, regular functions on `U_0 = E \ {∞}`. -/
private noncomputable def R0 : Subalgebra ℂ KE where
  carrier := {x : KE |
    (∃ p : Polynomial ℂ, x.a = algebraMap (Polynomial ℂ) (RatFunc ℂ) p) ∧
    (∃ q : Polynomial ℂ, x.b = algebraMap (Polynomial ℂ) (RatFunc ℂ) q)}
  algebraMap_mem' c := ⟨⟨Polynomial.C c, rfl⟩, ⟨0, (map_zero _).symm⟩⟩
  add_mem' := by
    rintro x y ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩ ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩
    exact ⟨⟨p₁ + p₂, by change x.a + y.a = _; rw [hp₁, hp₂, map_add]⟩,
      ⟨q₁ + q₂, by change x.b + y.b = _; rw [hq₁, hq₂, map_add]⟩⟩
  mul_mem' := by
    rintro x y ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩ ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩
    refine ⟨⟨p₁ * p₂ + P3Poly * q₁ * q₂, ?_⟩, ⟨p₁ * q₂ + q₁ * p₂, ?_⟩⟩
    · change x.a * y.a + P3 * x.b * y.b = _
      rw [hp₁, hp₂, hq₁, hq₂, P3]
      simp [map_add, map_mul]
    · change x.a * y.b + x.b * y.a = _
      rw [hp₁, hp₂, hq₁, hq₂]
      simp [map_add, map_mul]

/-- Overlap chart: `𝒪_E(U_0 ∩ U_1) = 𝒪_E(U_0)[(x³ - x)⁻¹]`, regular away from `∞` and 2-torsion. -/
private noncomputable def R01 : Subalgebra ℂ KE where
  carrier := {x : KE |
    (∃ (n : ℕ) (p : Polynomial ℂ), x.a = algebraMap (Polynomial ℂ) (RatFunc ℂ) p / P3 ^ n) ∧
    (∃ (m : ℕ) (q : Polynomial ℂ), x.b = algebraMap (Polynomial ℂ) (RatFunc ℂ) q / P3 ^ m)}
  algebraMap_mem' c :=
    ⟨⟨0, Polynomial.C c, by change RatFunc.C c = _ / P3 ^ 0; simp⟩,
     ⟨0, 0, by change (0 : RatFunc ℂ) = _ / P3 ^ 0; simp⟩⟩
  add_mem' := by
    rintro x y ⟨⟨n₁, p₁, hp₁⟩, ⟨m₁, q₁, hq₁⟩⟩ ⟨⟨n₂, p₂, hp₂⟩, ⟨m₂, q₂, hq₂⟩⟩
    refine ⟨⟨n₁ + n₂, p₁ * P3Poly ^ n₂ + p₂ * P3Poly ^ n₁, ?_⟩,
      ⟨m₁ + m₂, q₁ * P3Poly ^ m₂ + q₂ * P3Poly ^ m₁, ?_⟩⟩
    · change x.a + y.a = _
      rw [hp₁, hp₂, map_add, map_mul, map_mul, map_pow, map_pow]
      change _ = (_ * P3 ^ n₂ + _ * P3 ^ n₁) / P3 ^ (n₁ + n₂)
      rw [pow_add]
      field_simp [P3_ne_zero]
    · change x.b + y.b = _
      rw [hq₁, hq₂, map_add, map_mul, map_mul, map_pow, map_pow]
      change _ = (_ * P3 ^ m₂ + _ * P3 ^ m₁) / P3 ^ (m₁ + m₂)
      rw [pow_add]
      field_simp [P3_ne_zero]
  mul_mem' := by
    rintro x y ⟨⟨n₁, p₁, hp₁⟩, ⟨m₁, q₁, hq₁⟩⟩ ⟨⟨n₂, p₂, hp₂⟩, ⟨m₂, q₂, hq₂⟩⟩
    refine ⟨⟨n₁ + n₂ + (m₁ + m₂),
        p₁ * p₂ * P3Poly ^ (m₁ + m₂) + P3Poly * q₁ * q₂ * P3Poly ^ (n₁ + n₂), ?_⟩,
      ⟨n₁ + m₂ + (m₁ + n₂),
        p₁ * q₂ * P3Poly ^ (m₁ + n₂) + q₁ * p₂ * P3Poly ^ (n₁ + m₂), ?_⟩⟩
    · change x.a * y.a + P3 * x.b * y.b = _
      rw [hp₁, hp₂, hq₁, hq₂]
      simp only [map_add, map_mul, map_pow]
      change _ = (_ * P3 ^ (m₁ + m₂) + P3 * _ * _ * P3 ^ (n₁ + n₂)) / P3 ^ (n₁ + n₂ + (m₁ + m₂))
      simp only [pow_add]
      field_simp [P3_ne_zero]
    · change x.a * y.b + x.b * y.a = _
      rw [hp₁, hp₂, hq₁, hq₂]
      simp only [map_add, map_mul, map_pow]
      change _ = (_ * P3 ^ (m₁ + n₂) + _ * P3 ^ (n₁ + m₂)) / P3 ^ (n₁ + m₂ + (m₁ + n₂))
      simp only [pow_add]
      field_simp [P3_ne_zero]

/-- Chart 1: `𝒪_E(U_1)`, functions in `R01` that are regular at `∞`
(`deg(a) ≤ 0` and `deg(b) ≤ -2`). -/
private noncomputable def R1 : Subalgebra ℂ KE where
  carrier := {x : KE |
    x ∈ R01 ∧ (x.a = 0 ∨ x.a.intDegree ≤ 0) ∧ (x.b = 0 ∨ x.b.intDegree ≤ -2)}
  algebraMap_mem' c :=
    ⟨R01.algebraMap_mem c,
      Or.inr (by change (RatFunc.C c).intDegree ≤ 0; rw [RatFunc.intDegree_C]),
      Or.inl rfl⟩
  add_mem' := by
    rintro x y ⟨hx01, hxa, hxb⟩ ⟨hy01, hya, hyb⟩
    exact ⟨R01.add_mem hx01 hy01, intDegree_add_bound' hxa hya, intDegree_add_bound' hxb hyb⟩
  mul_mem' := by
    rintro x y ⟨hx01, hxa, hxb⟩ ⟨hy01, hya, hyb⟩
    refine ⟨R01.mul_mem hx01 hy01, ?_, ?_⟩
    · have h1 := intDegree_mul_bound hxa hya
      have h2 := intDegree_mul_bound (intDegree_mul_bound (Or.inr (le_of_eq P3_intDegree)) hxb) hyb
      have h2' : P3 * x.b * y.b = 0 ∨ (P3 * x.b * y.b).intDegree ≤ 0 :=
        h2.imp id (fun h => by omega)
      exact intDegree_add_bound' (h1.imp id (fun h => by omega)) h2'
    · have h1 := intDegree_mul_bound hxa hyb
      have h2 := intDegree_mul_bound hxb hya
      exact intDegree_add_bound' (h1.imp id (fun h => by omega)) (h2.imp id (fun h => by omega))

private lemma R0_le_R01 : R0 ≤ R01 := by
  rintro x ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  exact ⟨⟨0, p, by simp [hp]⟩, ⟨0, q, by simp [hq]⟩⟩

private lemma R1_le_R01 : R1 ≤ R01 := fun _ hx => hx.1

private lemma D_KE_mem_R0 {x : KE} (hx : x ∈ R0) : D_KE x ∈ R0 := by
  rcases hx with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  refine ⟨⟨2 * P3Poly * q.derivative + P3Poly.derivative * q, ?_⟩,
    ⟨2 * p.derivative, ?_⟩⟩
  · change 2 * P3 * ratDeriv x.b +
      algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative * x.b = _
    rw [hq, ratDeriv_poly, P3]
    simp [map_add, map_mul, map_ofNat]
  · change 2 * ratDeriv x.a = _
    rw [hp, ratDeriv_poly]
    simp [map_mul, map_ofNat]

private lemma ratDeriv_mem_P3_loc {z : RatFunc ℂ} {n : ℕ} {p : Polynomial ℂ}
    (hz : z = algebraMap (Polynomial ℂ) (RatFunc ℂ) p / P3 ^ n) :
    ∃ (k : ℕ) (r : Polynomial ℂ),
      ratDeriv z = algebraMap (Polynomial ℂ) (RatFunc ℂ) r / P3 ^ k := by
  refine ⟨n + 1, p.derivative * P3Poly - (n : Polynomial ℂ) * p * P3Poly.derivative, ?_⟩
  rw [hz]
  have hqn : P3 ^ n = algebraMap (Polynomial ℂ) (RatFunc ℂ) (P3Poly ^ n) := by
    rw [map_pow]; rfl
  rw [hqn]
  change ratDerivFun _ = _
  rw [ratDerivFun_div p (P3Poly ^ n) (pow_ne_zero n P3Poly_ne_zero)]
  have hdpow : (P3Poly ^ n).derivative =
      (n : Polynomial ℂ) * P3Poly ^ (n - 1) * P3Poly.derivative := by
    rw [Polynomial.derivative_pow, Polynomial.C_eq_natCast]
  rw [hdpow]
  simp only [map_sub, map_mul, map_pow, map_natCast]
  change (algebraMap (Polynomial ℂ) (RatFunc ℂ) p.derivative * P3 ^ n -
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p *
        ((n : RatFunc ℂ) * P3 ^ (n - 1) *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative)) / (P3 ^ n) ^ 2 =
    (algebraMap (Polynomial ℂ) (RatFunc ℂ) p.derivative * P3 -
      (n : RatFunc ℂ) * algebraMap (Polynomial ℂ) (RatFunc ℂ) p *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative) / P3 ^ (n + 1)
  cases n with
  | zero =>
    simp [P3_ne_zero]
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h1 : P3 ^ (m + 1) = P3 ^ m * P3 := pow_succ P3 m
    have h2 : P3 ^ (m + 2) = P3 ^ m * P3 ^ 2 := by rw [pow_add]
    rw [h1, h2]
    field_simp [P3_ne_zero]

private lemma D_KE_mem_R01 {x : KE} (hx : x ∈ R01) : D_KE x ∈ R01 := by
  rcases hx with ⟨⟨n, p, hp⟩, ⟨m, q, hq⟩⟩
  rcases ratDeriv_mem_P3_loc hp with ⟨k₁, r₁, hr₁⟩
  rcases ratDeriv_mem_P3_loc hq with ⟨k₂, r₂, hr₂⟩
  refine ⟨⟨k₂ + m, 2 * P3Poly * r₂ * P3Poly ^ m + P3Poly.derivative * q * P3Poly ^ k₂, ?_⟩,
    ⟨k₁, 2 * r₁, ?_⟩⟩
  · change 2 * P3 * ratDeriv x.b +
      algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative * x.b = _
    rw [hr₂, hq]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    change _ = (2 * P3 * _ * P3 ^ m + _ * _ * P3 ^ k₂) / P3 ^ (k₂ + m)
    rw [pow_add]
    field_simp [P3_ne_zero]
  · change 2 * ratDeriv x.a = _
    rw [hr₁]
    simp only [map_mul, map_ofNat]
    ring

private lemma P3Poly_deriv_intDegree :
    (algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative).intDegree = 2 := by
  rw [RatFunc.intDegree_polynomial, P3Poly_deriv]
  have h1 : (Polynomial.C (3 : ℂ) * Polynomial.X ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_C_mul (by norm_num : (3 : ℂ) ≠ 0), Polynomial.natDegree_X_pow]
  have h2 : (1 : Polynomial ℂ).natDegree = 0 := Polynomial.natDegree_one
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact congrArg Int.ofNat h1
  · rw [h1, h2]; omega

private lemma D_KE_mem_R1 {x : KE} (hx : x ∈ R1) : D_KE x ∈ R1 := by
  rcases hx with ⟨hx01, hxa, hxb⟩
  refine ⟨D_KE_mem_R01 hx01, ?_, ?_⟩
  · have hdb : ratDeriv x.b = 0 ∨ (ratDeriv x.b).intDegree ≤ -3 := by
      by_cases h0 : ratDeriv x.b = 0
      · exact Or.inl h0
      · right
        have hxb0 : x.b ≠ 0 := fun h => h0 (by rw [h, map_zero])
        have h1 := ratDeriv_intDegree_le_sub_one h0
        have h2 := hxb.resolve_left hxb0
        omega
    have h2 : (2 : RatFunc ℂ) = 0 ∨ (2 : RatFunc ℂ).intDegree ≤ 0 :=
      Or.inr (by rw [← map_ofNat RatFunc.C 2, RatFunc.intDegree_C])
    have ht1 := intDegree_mul_bound
      (intDegree_mul_bound h2 (Or.inr (le_of_eq P3_intDegree))) hdb
    have ht2 := intDegree_mul_bound (Or.inr (le_of_eq P3Poly_deriv_intDegree)) hxb
    exact intDegree_add_bound' (ht1.imp id (fun h => by omega)) (ht2.imp id (fun h => by omega))
  · have hda : ratDeriv x.a = 0 ∨ (ratDeriv x.a).intDegree ≤ -2 := by
      by_cases h0 : ratDeriv x.a = 0
      · exact Or.inl h0
      · exact Or.inr (ratDeriv_intDegree_le_neg_two hxa h0)
    have h2 : (2 : RatFunc ℂ) = 0 ∨ (2 : RatFunc ℂ).intDegree ≤ 0 :=
      Or.inr (by rw [← map_ofNat RatFunc.C 2, RatFunc.intDegree_C])
    change 2 * ratDeriv x.a = 0 ∨ (2 * ratDeriv x.a).intDegree ≤ -2
    exact (intDegree_mul_bound h2 hda).imp id (fun h => by omega)

/-- Restriction of `D_KE` to any `D_KE`-invariant `ℂ`-subalgebra of `KE`. -/
private noncomputable def restrictD (S : Subalgebra ℂ KE)
    (hS : ∀ {x : KE}, x ∈ S → D_KE x ∈ S) : Derivation ℂ S S where
  toFun x := ⟨D_KE x.1, hS x.2⟩
  map_add' x y := Subtype.ext (D_KE.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (D_KE.map_smul c x.1)
  map_one_eq_zero' := Subtype.ext D_KE.map_one_eq_zero
  leibniz' x y := Subtype.ext (D_KE.leibniz x.1 y.1)

/-- The two-chart Zariski affine open cover `{U_0, U_1}` of `E : y² = x³ - x`. -/
private noncomputable def ellipticSubalg2 (i j : Fin 2) : Subalgebra ℂ KE :=
  if i = 0 ∧ j = 0 then R0 else if i = 1 ∧ j = 1 then R1 else R01

private noncomputable def ellipticSubalg3 (i j k : Fin 2) : Subalgebra ℂ KE :=
  if i = 0 ∧ j = 0 ∧ k = 0 then R0 else if i = 1 ∧ j = 1 ∧ k = 1 then R1 else R01

private noncomputable def ellipticSubalg1 (i : Fin 2) : Subalgebra ℂ KE :=
  if i = 0 then R0 else R1

private lemma ellipticSubalg1_le_2L (i j : Fin 2) :
    ellipticSubalg1 i ≤ ellipticSubalg2 i j := by
  fin_cases i <;> fin_cases j <;>
    simp [ellipticSubalg1, ellipticSubalg2, R0_le_R01, R1_le_R01]

private lemma ellipticSubalg1_le_2R (i j : Fin 2) :
    ellipticSubalg1 j ≤ ellipticSubalg2 i j := by
  fin_cases i <;> fin_cases j <;>
    simp [ellipticSubalg1, ellipticSubalg2, R0_le_R01, R1_le_R01]

private lemma ellipticSubalg2_le_3_12 (i j k : Fin 2) :
    ellipticSubalg2 i j ≤ ellipticSubalg3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [ellipticSubalg2, ellipticSubalg3, R0_le_R01, R1_le_R01]

private lemma ellipticSubalg2_le_3_23 (i j k : Fin 2) :
    ellipticSubalg2 j k ≤ ellipticSubalg3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [ellipticSubalg2, ellipticSubalg3, R0_le_R01, R1_le_R01]

private lemma ellipticSubalg2_le_3_13 (i j k : Fin 2) :
    ellipticSubalg2 i k ≤ ellipticSubalg3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [ellipticSubalg2, ellipticSubalg3, R0_le_R01, R1_le_R01]

private lemma D_KE_mem_1 (i : Fin 2) {x : KE} (hx : x ∈ ellipticSubalg1 i) :
    D_KE x ∈ ellipticSubalg1 i := by
  fin_cases i
  · exact D_KE_mem_R0 hx
  · exact D_KE_mem_R1 hx

private lemma D_KE_mem_2 (i j : Fin 2) {x : KE} (hx : x ∈ ellipticSubalg2 i j) :
    D_KE x ∈ ellipticSubalg2 i j := by
  fin_cases i <;> fin_cases j
  · exact D_KE_mem_R0 hx
  · exact D_KE_mem_R01 hx
  · exact D_KE_mem_R01 hx
  · exact D_KE_mem_R1 hx

private lemma D_KE_mem_3 (i j k : Fin 2) {x : KE} (hx : x ∈ ellipticSubalg3 i j k) :
    D_KE x ∈ ellipticSubalg3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact D_KE_mem_R0 hx
  · exact D_KE_mem_R01 hx
  · exact D_KE_mem_R01 hx
  · exact D_KE_mem_R01 hx
  · exact D_KE_mem_R01 hx
  · exact D_KE_mem_R01 hx
  · exact D_KE_mem_R01 hx
  · exact D_KE_mem_R1 hx

private noncomputable def ellipticCover : CoverData (Fin 2) where
  R i := ellipticSubalg1 i
  R2 i j := ellipticSubalg2 i j
  R3 i j k := ellipticSubalg3 i j k
  instR _ := inferInstance
  instAlgR _ := inferInstance
  instR2 _ _ := inferInstance
  instAlgR2 _ _ := inferInstance
  instR3 _ _ _ := inferInstance
  instAlgR3 _ _ _ := inferInstance
  resL i j := Subalgebra.inclusion (ellipticSubalg1_le_2L i j)
  resR i j := Subalgebra.inclusion (ellipticSubalg1_le_2R i j)
  res12 i j k := Subalgebra.inclusion (ellipticSubalg2_le_3_12 i j k)
  res23 i j k := Subalgebra.inclusion (ellipticSubalg2_le_3_23 i j k)
  res13 i j k := Subalgebra.inclusion (ellipticSubalg2_le_3_13 i j k)
  compatL _ _ _ _ := rfl
  compatM _ _ _ _ := rfl
  compatR _ _ _ _ := rfl

private noncomputable def ellipticDeriv : GlobalDeriv ellipticCover where
  der i := restrictD (ellipticSubalg1 i) (D_KE_mem_1 i)
  der2 i j := restrictD (ellipticSubalg2 i j) (D_KE_mem_2 i j)
  der3 i j k := restrictD (ellipticSubalg3 i j k) (D_KE_mem_3 i j k)
  compatL _ _ _ := rfl
  compatR _ _ _ := rfl
  compat12 _ _ _ _ := rfl
  compat23 _ _ _ _ := rfl
  compat13 _ _ _ _ := rfl

/-- Transition function `u_{01} = y / x ∈ 𝒪_E(U_0 ∩ U_1)ˣ` for `L = 𝒪_E(∞)`. -/
private noncomputable def u01_val : KE := ⟨0, (RatFunc.X : RatFunc ℂ)⁻¹⟩
private noncomputable def u01_inv : KE := ⟨0, (RatFunc.X : RatFunc ℂ) / P3⟩

private lemma X_ne_zero : (RatFunc.X : RatFunc ℂ) ≠ 0 := by
  have h : (RatFunc.X : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X := rfl
  rw [h]
  exact algebraMap_poly_ne_zero Polynomial.X_ne_zero

private lemma u01_val_mem_R01 : u01_val ∈ R01 := by
  refine ⟨⟨0, 0, by simp [u01_val]⟩, ⟨1, Polynomial.X ^ 2 - 1, ?_⟩⟩
  change (RatFunc.X : RatFunc ℂ)⁻¹ =
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ 2 - 1) / P3 ^ 1
  have hP3 : P3 = (RatFunc.X : RatFunc ℂ) *
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ 2 - 1) := by
    have hpoly : P3Poly = Polynomial.X * (Polynomial.X ^ 2 - 1) := by
      simp [P3Poly]; ring
    rw [P3, hpoly, map_mul]
    rfl
  rw [pow_one, hP3]
  have hX2 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ 2 - 1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hP3
    exact P3_ne_zero hP3
  field_simp [X_ne_zero, hX2]

private lemma u01_inv_mem_R01 : u01_inv ∈ R01 :=
  ⟨⟨0, 0, by simp [u01_inv]⟩, ⟨1, Polynomial.X, by simp [u01_inv]⟩⟩

private lemma u01_mul_inv : u01_val * u01_inv = 1 := by
  apply KE.ext
  · change 0 * 0 + P3 * (RatFunc.X : RatFunc ℂ)⁻¹ * ((RatFunc.X : RatFunc ℂ) / P3) = 1
    field_simp [X_ne_zero, P3_ne_zero]
    ring
  · change (0 : RatFunc ℂ) * _ + _ * 0 = 0
    ring

private noncomputable def u01_unit : (R01 : Type)ˣ where
  val := ⟨u01_val, u01_val_mem_R01⟩
  inv := ⟨u01_inv, u01_inv_mem_R01⟩
  val_inv := Subtype.ext u01_mul_inv
  inv_val := Subtype.ext (by rw [mul_comm]; exact u01_mul_inv)

private noncomputable def ellipticBundle : LineBundleCocycle ellipticCover where
  u i j :=
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => u01_unit
    | ⟨1, _⟩, ⟨0, _⟩ => u01_unit⁻¹
    | ⟨1, _⟩, ⟨1, _⟩ => 1
  cocycle i j k := by
    fin_cases i <;> fin_cases j <;> fin_cases k
    · exact Subtype.ext (one_mul (1 : KE))
    · exact Subtype.ext (one_mul u01_val)
    · exact Subtype.ext u01_mul_inv
    · exact Subtype.ext (mul_one u01_val)
    · exact Subtype.ext (mul_one u01_inv)
    · exact Subtype.ext (by rw [mul_comm]; exact u01_mul_inv)
    · exact Subtype.ext (one_mul u01_inv)
    · exact Subtype.ext (one_mul (1 : KE))

private lemma elliptic_cup_01_b :
    (cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1).1.b =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ 2 + 1) / P3 := by
  have h1 : cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1 =
      u01_unit.inv * (restrictD R01 D_KE_mem_R01) u01_unit.val := by
    change evalForm (ellipticDeriv.der2 0 1) (logDerivCocycle ellipticBundle 0 1) = _
    simp only [logDerivCocycle, evalForm_smul, evalForm_D]
    rfl
  rw [h1]
  change (u01_inv * D_KE u01_val).b = _
  have hXinv : ratDeriv ((RatFunc.X : RatFunc ℂ)⁻¹) = -((RatFunc.X : RatFunc ℂ) ^ 2)⁻¹ := by
    have hmul : (RatFunc.X : RatFunc ℂ) * (RatFunc.X : RatFunc ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ X_ne_zero
    have hd := congrArg ratDeriv hmul
    rw [ratDeriv.leibniz, ratDeriv_X, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul,
      mul_one] at hd
    have hstep : (RatFunc.X : RatFunc ℂ) * ratDeriv ((RatFunc.X : RatFunc ℂ)⁻¹) =
        -((RatFunc.X : RatFunc ℂ)⁻¹) := eq_neg_of_add_eq_zero_left hd
    have hmul' := congrArg ((RatFunc.X : RatFunc ℂ)⁻¹ * ·) hstep
    simp only [← mul_assoc, inv_mul_cancel₀ X_ne_zero, one_mul] at hmul'
    rw [hmul']
    field_simp [X_ne_zero]
  change 0 * (2 * ratDeriv 0) +
      ((RatFunc.X : RatFunc ℂ) / P3) *
        (2 * P3 * ratDeriv ((RatFunc.X : RatFunc ℂ)⁻¹) +
          algebraMap (Polynomial ℂ) (RatFunc ℂ) P3Poly.derivative *
            (RatFunc.X : RatFunc ℂ)⁻¹) = _
  rw [hXinv, P3Poly_deriv, P3, P3Poly]
  simp only [map_sub, map_add, map_mul, map_pow, map_one]
  have hX : algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X = RatFunc.X := rfl
  have hC3 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C 3) = 3 :=
    map_ofNat RatFunc.C 3
  rw [hX, hC3]
  have hP3' : (RatFunc.X : RatFunc ℂ) ^ 3 - RatFunc.X ≠ 0 := by
    simpa [P3, P3Poly, hX] using P3_ne_zero
  field_simp [X_ne_zero, hP3']
  ring

private lemma two_cup_01_not_coboundary :
    ¬ ∃ (x₀ : R0) (x₁ : R1),
      (x₁ : KE).b - (x₀ : KE).b =
        -(2 * (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ 2 + 1) / P3)) := by
  rintro ⟨x₀, x₁, hEq⟩
  set w : RatFunc ℂ :=
    -(2 * (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ 2 + 1) / P3))
  have hX2p1_ne : (Polynomial.X ^ 2 + 1 : Polynomial ℂ) ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval (0 : ℂ)) h
    simp at h0
  have hX2p1_deg : (Polynomial.X ^ 2 + 1 : Polynomial ℂ).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 2
    · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one]; omega
  have h2_ne : (2 : RatFunc ℂ) ≠ 0 := by norm_num
  have hdiv_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ 2 + 1) / P3 ≠ 0 :=
    div_ne_zero (algebraMap_poly_ne_zero hX2p1_ne) P3_ne_zero
  have hw_ne : w ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h2_ne hdiv_ne)
  have hw_deg : w.intDegree = -1 := by
    simp only [w, RatFunc.intDegree_neg]
    rw [RatFunc.intDegree_mul h2_ne hdiv_ne,
      ← map_ofNat RatFunc.C 2, RatFunc.intDegree_C, zero_add,
      RatFunc.intDegree_div (algebraMap_poly_ne_zero hX2p1_ne) P3_ne_zero,
      RatFunc.intDegree_polynomial, hX2p1_deg, P3_intDegree]
    norm_num
  have hx0_deg : (x₀ : KE).b = 0 ∨ 0 ≤ (x₀ : KE).b.intDegree := by
    rcases x₀.2.2 with ⟨q₀, hq₀⟩
    right
    rw [hq₀, RatFunc.intDegree_polynomial]
    exact Int.natCast_nonneg q₀.natDegree
  have hx1_deg : (x₁ : KE).b = 0 ∨ (x₁ : KE).b.intDegree ≤ -2 := x₁.2.2.2
  by_cases hx0 : (x₀ : KE).b = 0
  · rw [hx0, sub_zero] at hEq
    rcases hx1_deg with hx1 | hx1
    · exact hw_ne (hEq.symm.trans hx1)
    · rw [hEq, hw_deg] at hx1
      omega
  · have h0le : 0 ≤ (x₀ : KE).b.intDegree := hx0_deg.resolve_left hx0
    have hx0_eq : (x₀ : KE).b = (x₁ : KE).b + (-w) := by
      linear_combination -hEq
    have hnw_ne : -w ≠ 0 := neg_ne_zero.mpr hw_ne
    have hnw_deg : (-w).intDegree = -1 := by rw [RatFunc.intDegree_neg, hw_deg]
    by_cases hx1 : (x₁ : KE).b = 0
    · rw [hx1, zero_add] at hx0_eq
      rw [hx0_eq, hnw_deg] at h0le
      omega
    · have h1le : (x₁ : KE).b.intDegree ≤ -2 := hx1_deg.resolve_left hx1
      have hmax := RatFunc.intDegree_add_le hnw_ne (by rw [← hx0_eq]; exact hx0)
      rw [← hx0_eq, hnw_deg] at hmax
      omega

private lemma elliptic_nondegeneracy :
    ∃ (I : Type) (X : CoverData I) (L : LineBundleCocycle X) (D : GlobalDeriv X)
      (P : ∀ i : I, DiffOp1 (X.R i)),
      (∀ i, (P i).symbol = D.der i) ∧
      ¬ CohomEqO X (diffCoboundary L D P) (cupCocycle D (logDerivCocycle L)) ∧
      ¬ CohomEqOmega X (fun i j => -logDerivCocycle L i j) (logDerivCocycle L) := by
  let P : ∀ i : Fin 2, DiffOp1 (ellipticCover.R i) := fun i => mkDiffOp 0 (ellipticDeriv.der i)
  refine ⟨Fin 2, ellipticCover, ellipticBundle, ellipticDeriv, P, fun _ => rfl, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    have h01 := hb 0 1
    dsimp only at h01
    rw [diffCoboundary_eq ellipticCover ellipticBundle ellipticDeriv P 0 1] at h01
    have hP0 : (P 0).toLinearMap 1 = 0 := by
      simp [P, mkDiffOp]
    have hP1 : (P 1).toLinearMap 1 = 0 := by
      simp [P, mkDiffOp]
    rw [hP0, hP1, map_zero, map_zero, sub_self, zero_sub] at h01
    have hneg2 :
        -cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1 -
          cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1 =
        -(2 * cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1) := by ring
    rw [hneg2] at h01
    apply two_cup_01_not_coboundary
    refine ⟨b 0, b 1, ?_⟩
    have hval := congrArg (fun z : ellipticCover.R2 0 1 => z.1.b) h01
    rw [← elliptic_cup_01_b]
    have hsub : (ellipticCover.resR 0 1 (b 1) - ellipticCover.resL 0 1 (b 0)).1.b =
        (b 1).1.b - (b 0).1.b := rfl
    have hmul2 :
        (-(2 * cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1)).1.b =
        -(2 * (cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1).1.b) := by
      change -(2 * (cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1).1.b +
        0 * (cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1).1.a) = _
      ring
    change (b 1).1.b - (b 0).1.b =
      -(2 * (cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1).1.b)
    rw [← hsub, ← hmul2]
    exact hval.symm
  · rintro ⟨β, hβ⟩
    have h01 := hβ 0 1
    dsimp only at h01
    have hev := congrArg (evalForm (ellipticDeriv.der2 0 1)) h01
    have hL : evalForm (ellipticDeriv.der2 0 1) (kaehlerMap (ellipticCover.resL 0 1) (β 0)) =
        ellipticCover.resL 0 1 (evalForm (ellipticDeriv.der 0) (β 0)) :=
      evalForm_kaehlerMap _ _ _ (ellipticDeriv.compatL 0 1) (β 0)
    have hR : evalForm (ellipticDeriv.der2 0 1) (kaehlerMap (ellipticCover.resR 0 1) (β 1)) =
        ellipticCover.resR 0 1 (evalForm (ellipticDeriv.der 1) (β 1)) :=
      evalForm_kaehlerMap _ _ _ (ellipticDeriv.compatR 0 1) (β 1)
    simp only [evalForm, map_sub, map_neg] at hev
    simp only [evalForm] at hL hR
    rw [hL, hR] at hev
    have hstep :
        -(evalForm (ellipticDeriv.der2 0 1) (logDerivCocycle ellipticBundle 0 1)) -
          evalForm (ellipticDeriv.der2 0 1) (logDerivCocycle ellipticBundle 0 1) =
        -(2 * cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1) := by
      change -(cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1) -
          cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1 = _
      ring
    simp only [evalForm] at hstep
    rw [hstep] at hev
    apply two_cup_01_not_coboundary
    let x₀ : ellipticCover.R 0 := evalForm (ellipticDeriv.der 0) (β 0)
    let x₁ : ellipticCover.R 1 := evalForm (ellipticDeriv.der 1) (β 1)
    refine ⟨⟨x₀.1, x₀.2⟩, ⟨x₁.1, x₁.2⟩, ?_⟩
    have hval := congrArg (fun z : ellipticCover.R2 0 1 => z.1.b) hev
    rw [← elliptic_cup_01_b]
    have hsub :
        (ellipticCover.resR 0 1 x₁ - ellipticCover.resL 0 1 x₀).1.b = x₁.1.b - x₀.1.b := rfl
    have hmul2 :
        (-(2 * cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1)).1.b =
        -(2 * (cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1).1.b) := by
      change -(2 * (cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1).1.b +
        0 * (cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1).1.a) = _
      ring
    change x₁.1.b - x₀.1.b =
      -(2 * (cupCocycle ellipticDeriv (logDerivCocycle ellipticBundle) 0 1).1.b)
    rw [← hsub, ← hmul2]
    exact hval.symm

end OMA.P_mo_325381

theorem OMA.solution : type_of% @OMA.S_mo_325381.main :=
  ⟨fun X L => OMA.P_mo_325381.logDeriv_isCocycle X L,
   fun X L D P hP => OMA.P_mo_325381.diffCoboundary_props X L D P hP,
   fun u P φ f p => OMA.P_mo_325381.duality_props u P φ f p,
   fun X L α hα => OMA.P_mo_325381.jet_and_dual_props X L α hα,
   OMA.P_mo_325381.elliptic_nondegeneracy⟩
