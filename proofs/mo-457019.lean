import OMAStatements.S_mo_457019

namespace OMA.P457019

open CategoryTheory OMA.S_mo_457019

section Helpers

private lemma qi {K : Type} [Field K] {Y₁ Y₂ : LieYamagutiAlgebra K}
    {f g : Y₁ ⟶ Y₂} (h : f.toLinearMap = g.toLinearMap) : f = g := by
  obtain ⟨tf, mf1, mf2⟩ := f
  obtain ⟨tg, mg1, mg2⟩ := g
  simp only at h
  subst h
  rfl

private lemma q4 {K : Type} [Field K] {Y₁ Y₂ : LieYamagutiAlgebra K}
    (h : Y₁ = Y₂) {M : Type} (hc₁ : Y₁.carrier = M) (hc₂ : Y₂.carrier = M) (x : Y₁) :
    cast hc₂ ((eqToHom h).toLinearMap x) = cast hc₁ x := by
  subst h
  rfl

private lemma qh {K : Type} [Field K] {M : Type}
    {ag : AddCommGroup M} {mod : Module K M}
    {b₁ b₂ : M →ₗ[K] M →ₗ[K] M} {t₁ t₂ : M →ₗ[K] M →ₗ[K] M →ₗ[K] M}
    {bs₁ bs₂ ts₁ ts₂ jc₁ jc₂ tc₁ tc₂ db₁ db₂ dt₁ dt₂}
    (h : (⟨M, ag, mod, b₁, t₁, bs₁, ts₁, jc₁, tc₁, db₁, dt₁⟩ : LieYamagutiAlgebra K) =
      ⟨M, ag, mod, b₂, t₂, bs₂, ts₂, jc₂, tc₂, db₂, dt₂⟩) : b₁ = b₂ := by
  cases h
  rfl

private noncomputable def qj {K : Type} [Field K] {Y₁ Y₂ : LieYamagutiAlgebra K}
    (e : Y₁ ≅ Y₂) : Y₁ ≃ₗ[K] Y₂ where
  toLinearMap := e.hom.toLinearMap
  invFun := e.inv.toLinearMap
  left_inv x := by
    have h := congrArg (fun (g : Y₁ ⟶ Y₁) => g.toLinearMap x) e.hom_inv_id
    exact h
  right_inv y := by
    have h := congrArg (fun (g : Y₂ ⟶ Y₂) => g.toLinearMap y) e.inv_hom_id
    exact h

end Helpers

section ScaledKW

private lemma q8 {K : Type} [Field K] (L : LeftLeibnizAlgebra K) (r : K) :
    r • (0 : L) = 0 :=
  smul_zero r

noncomputable def q6 (K : Type) [Field K] (lam : K) (L : LeftLeibnizAlgebra K) :
    LieYamagutiAlgebra K where
  carrier := L
  addCommGroup := L.addCommGroup
  module := L.module
  bracket := lam • kwBracket L
  trilinear := (lam ^ 2) • kwTrilinear L
  bracket_self := fun a => by
    simp only [LinearMap.smul_apply]
    exact (congrArg (lam • ·) ((kwObj L).bracket_self a)).trans (q8 L lam)
  trilinear_self := fun a c => by
    simp only [LinearMap.smul_apply]
    exact (congrArg (lam ^ 2 • ·) ((kwObj L).trilinear_self a c)).trans
      (q8 L (lam ^ 2))
  jacobi_cyclic := fun a b c => by
    simp only [LinearMap.smul_apply, map_smul, smul_smul, ← sq]
    rw [← smul_add, ← smul_add, ← smul_add, ← smul_add, ← smul_add]
    have h0 := (kwObj L).jacobi_cyclic a b c
    exact (congrArg (lam ^ 2 • ·) h0).trans (q8 L (lam ^ 2))
  trilinear_cyclic := fun a b c d => by
    simp only [LinearMap.smul_apply, map_smul, smul_smul]
    rw [← smul_add, ← smul_add]
    have h0 := (kwObj L).trilinear_cyclic a b c d
    exact (congrArg ((lam * lam ^ 2) • ·) h0).trans (q8 L (lam * lam ^ 2))
  deriv_bracket := fun a b c d => by
    simp only [LinearMap.smul_apply, map_smul, smul_smul, ← smul_add]
    rw [mul_comm (lam ^ 2) lam]
    exact congrArg ((lam * lam ^ 2) • ·) ((kwObj L).deriv_bracket a b c d)
  deriv_trilinear := fun a b c d e => by
    simp only [LinearMap.smul_apply, map_smul, smul_smul, ← smul_add]
    exact congrArg ((lam ^ 2 * lam ^ 2) • ·) ((kwObj L).deriv_trilinear a b c d e)

noncomputable def q9 (K : Type) [Field K] (lam : K) :
    LeftLeibnizAlgebra K ⥤ LieYamagutiAlgebra K where
  obj := q6 K lam
  map {X Y} f :=
    { toLinearMap := f.toLinearMap
      map_bracket' := fun a b => by
        let a' : X.carrier := a
        let b' : X.carrier := b
        change f.toLinearMap (lam • kwBracket X a' b') =
          lam • kwBracket Y (f.toLinearMap a') (f.toLinearMap b')
        have hk := ((kinyonWeinsteinFunctor K).map f).map_bracket' a' b'
        dsimp [kinyonWeinsteinFunctor, kwObj] at hk
        rw [map_smul]
        exact congrArg (lam • ·) hk
      map_trilinear' := fun a b c => by
        let a' : X.carrier := a
        let b' : X.carrier := b
        let c' : X.carrier := c
        change f.toLinearMap ((lam ^ 2) • kwTrilinear X a' b' c') =
          (lam ^ 2) • kwTrilinear Y (f.toLinearMap a') (f.toLinearMap b') (f.toLinearMap c')
        have hk := ((kinyonWeinsteinFunctor K).map f).map_trilinear' a' b' c'
        dsimp [kinyonWeinsteinFunctor, kwObj] at hk
        rw [map_smul]
        exact congrArg ((lam ^ 2) • ·) hk }
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma q3 (K : Type) [Field K] (L : LeftLeibnizAlgebra K) :
    q6 K 1 L = kwObj L := by
  dsimp [q6, kwObj]
  simp only [one_pow, one_smul]

private lemma qk (K : Type) [Field K] :
    q9 K 1 = kinyonWeinsteinFunctor K := by
  refine CategoryTheory.Functor.ext (fun L => q3 K L) ?_
  intro X Y f
  apply qi
  ext x
  let x' : (q6 K 1 X).carrier := x
  have hx : (eqToHom (q3 K X)).toLinearMap x' = x' :=
    q4 (q3 K X) rfl rfl x'
  have hy : (eqToHom (q3 K Y).symm).toLinearMap (f.toLinearMap x') =
      f.toLinearMap x' :=
    q4 (q3 K Y).symm rfl rfl (f.toLinearMap x')
  change f.toLinearMap x' =
    (eqToHom (q3 K Y).symm).toLinearMap
      (f.toLinearMap ((eqToHom (q3 K X)).toLinearMap x'))
  exact ((congrArg (fun z => (eqToHom (q3 K Y).symm).toLinearMap (f.toLinearMap z))
    hx).trans hy).symm

end ScaledKW

section WitnessAlgebra

noncomputable def exAlg (K : Type) [Field K] : LeftLeibnizAlgebra K where
  carrier := K × K
  addCommGroup := inferInstance
  module := inferInstance
  mul :=
    { toFun := fun x =>
        { toFun := fun y => (0, x.1 * y.2)
          map_add' := fun y₁ y₂ => by
            ext <;> dsimp <;> ring
          map_smul' := fun r y => by
            ext <;> dsimp <;> ring }
      map_add' := fun x₁ x₂ => by
        ext <;> dsimp <;> ring
      map_smul' := fun r x => by
        ext <;> dsimp <;> ring }
  leibniz := fun x y z => by
    ext <;> dsimp <;> ring

private lemma qc (K : Type) [Field K] :
    (kwBracket (exAlg K) (1, 0) (0, 1) : K × K) = ((0 : K), (1 : K)) := by
  change ((0 : K) - 0, (1 : K) * 1 - 0 * 0) = ((0 : K), (1 : K))
  simp only [sub_zero, mul_one, mul_zero]

private lemma ql (K : Type) [Field K] : Function.Injective (q9 K) := by
  intro lam₁ lam₂ h
  have hobj : q6 K lam₁ (exAlg K) = q6 K lam₂ (exAlg K) :=
    congrArg (fun F => F.obj (exAlg K)) h
  have hb := qh hobj
  have hpt := congrArg (fun b => (b (1, 0) (0, 1)).2) hb
  change (lam₁ • (kwBracket (exAlg K) (1, 0) (0, 1) : K × K)).2 =
    (lam₂ • (kwBracket (exAlg K) (1, 0) (0, 1) : K × K)).2 at hpt
  rw [qc K] at hpt
  change lam₁ * 1 = lam₂ * 1 at hpt
  simpa only [mul_one] using hpt

private lemma qe (K : Type) [Field K] :
    IsEmpty (q9 K 0 ≅ kinyonWeinsteinFunctor K) := by
  refine ⟨fun e => ?_⟩
  let φ := e.hom.app (exAlg K)
  let ψ := e.inv.app (exAlg K)
  have hinv (z : kwObj (exAlg K)) : φ.toLinearMap (ψ.toLinearMap z) = z :=
    congrArg (fun (g : kwObj (exAlg K) ⟶ kwObj (exAlg K)) => g.toLinearMap z)
      (e.inv_hom_id_app (exAlg K))
  have hzero (a b : (q9 K 0).obj (exAlg K)) :
      (kwObj (exAlg K)).bracket (φ.toLinearMap a) (φ.toLinearMap b) = 0 := by
    have hmap := φ.map_bracket' a b
    change φ.toLinearMap (((q9 K 0).obj (exAlg K)).bracket a b) =
      (kwObj (exAlg K)).bracket (φ.toLinearMap a) (φ.toLinearMap b) at hmap
    rw [← hmap]
    have h0 : ((q9 K 0).obj (exAlg K)).bracket a b = 0 := by
      change (0 : K) • kwBracket (exAlg K) a b = 0
      rw [zero_smul]
    rw [h0]
    exact map_zero φ.toLinearMap
  have h1 := hzero (ψ.toLinearMap (1, 0)) (ψ.toLinearMap (0, 1))
  rw [hinv (1, 0), hinv (0, 1)] at h1
  change (kwBracket (exAlg K) (1, 0) (0, 1) : K × K) = (0, 0) at h1
  rw [qc K] at h1
  exact one_ne_zero (congrArg Prod.snd h1)

end WitnessAlgebra

section LieQuotient

noncomputable def q0 {K : Type} [Field K] (L : LeftLeibnizAlgebra K) : Submodule K L :=
  Submodule.span K {z : L | ∃ x : L, z = L.mul x x}

private lemma q1 {K : Type} [Field K] (L : LeftLeibnizAlgebra K) (x : L) :
    L.mul x x ∈ q0 L :=
  Submodule.subset_span ⟨x, rfl⟩

private lemma qd {K : Type} [Field K] (L : LeftLeibnizAlgebra K) (a : L) :
    ∀ {z : L}, z ∈ q0 L → L.mul a z ∈ q0 L := by
  intro z hz
  refine Submodule.span_induction (p := fun w _ => L.mul a w ∈ q0 L) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, rfl⟩
    have hleib := L.leibniz a x x
    have hsum := L.mul (L.mul a x + x) (L.mul a x + x)
    have hrel :
        L.mul a (L.mul x x) =
          L.mul (L.mul a x + x) (L.mul a x + x) - L.mul (L.mul a x) (L.mul a x) - L.mul x x := by
      simp only [map_add, LinearMap.add_apply]
      rw [hleib]
      abel
    rw [hrel]
    exact sub_mem (sub_mem (q1 L _) (q1 L _))
      (q1 L _)
  · simp only [map_zero, zero_mem]
  · intro u v _ _ hu hv
    rw [map_add]
    exact add_mem hu hv
  · intro r u _ hu
    rw [map_smul]
    exact Submodule.smul_mem (q0 L) r hu

private lemma q7 {K : Type} [Field K] (L : LeftLeibnizAlgebra K) :
    ∀ {z : L}, z ∈ q0 L → ∀ b : L, L.mul z b = 0 := by
  intro z hz
  refine Submodule.span_induction (p := fun w _ => ∀ b : L, L.mul w b = 0) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, rfl⟩ b
    exact add_eq_right.mp (L.leibniz x x b).symm
  · intro b
    simp only [map_zero, LinearMap.zero_apply]
  · intro u v _ _ hu hv b
    simp only [map_add, LinearMap.add_apply, hu b, hv b, add_zero]
  · intro r u _ hu b
    simp only [map_smul, LinearMap.smul_apply, hu b, smul_zero]

noncomputable def q2 {K : Type} [Field K] (L : LeftLeibnizAlgebra K) :
    (L ⧸ q0 L) →ₗ[K] (L ⧸ q0 L) →ₗ[K] (L ⧸ q0 L) :=
  (q0 L).liftQ
    { toFun := fun a =>
        (q0 L).liftQ ((q0 L).mkQ.comp (L.mul a)) (by
          intro z hz
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact qd L a hz)
      map_add' := fun a₁ a₂ => by
        apply Submodule.quot_hom_ext
        intro b
        simp only [LinearMap.add_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
          Submodule.mkQ_apply, map_add]
      map_smul' := fun r a => by
        apply Submodule.quot_hom_ext
        intro b
        simp only [RingHom.id_apply, LinearMap.smul_apply, Submodule.liftQ_apply,
          LinearMap.comp_apply, Submodule.mkQ_apply, map_smul] }
    (by
      intro z hz
      rw [LinearMap.mem_ker]
      apply Submodule.quot_hom_ext
      intro b
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Submodule.liftQ_apply,
        LinearMap.comp_apply, Submodule.mkQ_apply, q7 L hz b,
        Submodule.Quotient.mk_zero])

private lemma qg {K : Type} [Field K] (L : LeftLeibnizAlgebra K) (a b : L) :
    q2 L (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (L.mul a b) :=
  rfl

private lemma qb {K : Type} [Field K] (L : LeftLeibnizAlgebra K)
    (u : L ⧸ q0 L) : q2 L u u = 0 := by
  refine Submodule.Quotient.induction_on _ u (fun x => ?_)
  rw [qg, Submodule.Quotient.mk_eq_zero]
  exact q1 L x

private lemma qa {K : Type} [Field K] (L : LeftLeibnizAlgebra K)
    (u v : L ⧸ q0 L) : q2 L u v = -q2 L v u := by
  have h := qb L (u + v)
  simp only [map_add, LinearMap.add_apply, qb L u, qb L v,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

noncomputable def qObj {K : Type} [Field K] (L : LeftLeibnizAlgebra K) : LieYamagutiAlgebra K where
  carrier := L ⧸ q0 L
  addCommGroup := inferInstance
  module := inferInstance
  bracket := q2 L
  trilinear := 0
  bracket_self := qb L
  trilinear_self := fun _ _ => rfl
  jacobi_cyclic := fun a b c => by
    refine Submodule.Quotient.induction_on _ a (fun x => ?_)
    refine Submodule.Quotient.induction_on _ b (fun y => ?_)
    refine Submodule.Quotient.induction_on _ c (fun z => ?_)
    dsimp
    rw [zero_add, zero_add, zero_add]
    have hleib :
        q2 L (Submodule.Quotient.mk x)
          (q2 L (Submodule.Quotient.mk y) (Submodule.Quotient.mk z)) =
        q2 L (q2 L (Submodule.Quotient.mk x) (Submodule.Quotient.mk y))
          (Submodule.Quotient.mk z) +
        q2 L (Submodule.Quotient.mk y)
          (q2 L (Submodule.Quotient.mk x) (Submodule.Quotient.mk z)) := by
      simp only [qg]
      rw [← Submodule.Quotient.mk_add, L.leibniz x y z]
    have h1 :
        q2 L (q2 L (Submodule.Quotient.mk y) (Submodule.Quotient.mk z))
          (Submodule.Quotient.mk x) =
        -q2 L (Submodule.Quotient.mk x)
          (q2 L (Submodule.Quotient.mk y) (Submodule.Quotient.mk z)) :=
      qa L _ _
    have h2 :
        q2 L (Submodule.Quotient.mk y)
          (q2 L (Submodule.Quotient.mk x) (Submodule.Quotient.mk z)) =
        q2 L (q2 L (Submodule.Quotient.mk z) (Submodule.Quotient.mk x))
          (Submodule.Quotient.mk y) := by
      rw [qa L (Submodule.Quotient.mk z) (Submodule.Quotient.mk x),
        map_neg, LinearMap.neg_apply, qa L _ (Submodule.Quotient.mk y), neg_neg]
    rw [h1, hleib, h2]
    abel
  trilinear_cyclic := fun _ _ _ _ => by simp
  deriv_bracket := fun _ _ _ _ => by simp
  deriv_trilinear := fun _ _ _ _ _ => by simp

noncomputable def q5 (K : Type) [Field K] :
    LeftLeibnizAlgebra K ⥤ LieYamagutiAlgebra K where
  obj := qObj
  map {X Y} f :=
    { toLinearMap := (q0 X).mapQ (q0 Y) f.toLinearMap (by
        dsimp [q0]
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        change f.toLinearMap (X.mul x x) ∈ q0 Y
        rw [f.map_mul']
        exact q1 Y _)
      map_bracket' := fun a b => by
        refine Submodule.Quotient.induction_on _ a (fun x => ?_)
        refine Submodule.Quotient.induction_on _ b (fun y => ?_)
        change (q0 X).mapQ (q0 Y) f.toLinearMap _
          (q2 X (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)) =
          q2 Y ((q0 X).mapQ (q0 Y) f.toLinearMap _ (Submodule.Quotient.mk x))
            ((q0 X).mapQ (q0 Y) f.toLinearMap _ (Submodule.Quotient.mk y))
        simp only [qg, Submodule.mapQ_apply]
        exact congrArg Submodule.Quotient.mk (f.map_mul' x y)
      map_trilinear' := fun _ _ _ => by
        change _ = (0 : (qObj Y).carrier)
        exact map_zero _ }
  map_id L := by
    apply qi
    apply Submodule.quot_hom_ext
    intro x
    rfl
  map_comp f g := by
    apply qi
    apply Submodule.quot_hom_ext
    intro x
    rfl

private noncomputable def exFst (K : Type) [Field K] : (exAlg K).carrier →ₗ[K] K where
  toFun := Prod.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def qm (K : Type) [Field K] :
    (qObj (exAlg K)).carrier ≃ₗ[K] K where
  toLinearMap := (q0 (exAlg K)).liftQ (exFst K) (by
    dsimp [q0]
    rw [Submodule.span_le]
    rintro z ⟨x, rfl⟩
    rfl)
  invFun k := Submodule.Quotient.mk (k, 0)
  left_inv u := by
    refine Submodule.Quotient.induction_on _ u (fun x => ?_)
    let y : (exAlg K).carrier := (x.1, 0)
    have hy : Submodule.Quotient.mk (p := q0 (exAlg K)) y =
        Submodule.Quotient.mk (p := q0 (exAlg K)) x := by
      rw [Submodule.Quotient.eq]
      have h01 : ((0 : K), (1 : K)) ∈ q0 (exAlg K) := by
        have hm := q1 (exAlg K) (1, 1)
        change ((0 : K), (1 : K) * 1) ∈ q0 (exAlg K) at hm
        rwa [mul_one] at hm
      have hsm : (-x.2) • ((0 : K), (1 : K)) ∈ q0 (exAlg K) :=
        Submodule.smul_mem _ (-x.2) h01
      have hpair : y - x = (-x.2) • ((0 : K), (1 : K)) := by
        change (x.1 - x.1, (0 : K) - x.2) = ((-x.2) * 0, (-x.2) * 1)
        apply Prod.ext <;> ring
      rw [hpair]
      exact hsm
    exact hy
  right_inv k := rfl

private noncomputable def qn (K : Type) [Field K] (lam : K) :
    ((q9 K lam).obj (exAlg K)).carrier ≃ₗ[K] K × K where
  toFun := id
  invFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private lemma qf (K : Type) [Field K] (lam : K) :
    IsEmpty (q5 K ≅ q9 K lam) := by
  refine ⟨fun e => ?_⟩
  let eqv := (qj (e.app (exAlg K))).trans (qn K lam)
  have hdim1 : Module.finrank K ((q5 K).obj (exAlg K)).carrier = 1 := by
    change Module.finrank K (qObj (exAlg K)).carrier = 1
    rw [(qm K).finrank_eq, Module.finrank_self K]
  have hdim2 : Module.finrank K (K × K) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self K]
  have hfin := eqv.finrank_eq
  rw [hdim1, hdim2] at hfin
  exact absurd hfin (by decide)

end LieQuotient

theorem main_proof :
    ∀ (K : Type) [Field K],
      ∃ (F : K → (LeftLeibnizAlgebra K ⥤ LieYamagutiAlgebra K))
        (Q : LeftLeibnizAlgebra K ⥤ LieYamagutiAlgebra K),
        F 1 = kinyonWeinsteinFunctor K ∧
        Function.Injective F ∧
        IsEmpty (F 0 ≅ kinyonWeinsteinFunctor K) ∧
        (∀ lam : K, IsEmpty (Q ≅ F lam)) := by
  intro K _
  exact ⟨q9 K, q5 K, qk K, ql K,
    qe K, qf K⟩

end OMA.P457019

theorem OMA.solution : type_of% @OMA.S_mo_457019.main := OMA.P457019.main_proof
