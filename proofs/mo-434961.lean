import OMAStatements.S_mo_434961

open OMA.S_mo_434961

private theorem algEquiv_module_hom_iff
    (R H₁ H₂ : Type) [CommRing R] [Ring H₁] [Ring H₂] [Algebra R H₁] [Algebra R H₂]
    (φ : H₁ ≃ₐ[R] H₂)
    (M N : Type) [AddCommGroup M] [AddCommGroup N] [Module H₂ M] [Module H₂ N]
    (f : M →+ N) :
    (∀ (h : H₂) (m : M), f (h • m) = h • f m) ↔
    (∀ (h : H₁) (m : M), f (φ h • m) = φ h • f m) := by
  constructor
  · intro h₂ h₁ m
    exact h₂ (φ h₁) m
  · intro h₁ h₂ m
    have := h₁ (φ.symm h₂) m
    simpa only [AlgEquiv.apply_symm_apply] using this

private theorem tensorPairAction_comm_natural
    (R H M N : Type) [CommRing R] [Ring H] [Algebra R H]
    [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
    [AddCommGroup N] [Module R N] [Module H N] [IsScalarTower R H N]
    (u : TensorProduct R H H) (t : TensorProduct R M N) :
    TensorProduct.comm R M N (tensorPairAction R H M N u t) =
      tensorPairAction R H N M (TensorProduct.comm R H H u) (TensorProduct.comm R M N t) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | tmul m n =>
      simp [tensorPairAction, lsmulLin]

private theorem tensorPairAction_one_tmul_one
    (R H : Type) [CommRing R] [Ring H] [Algebra R H]
    (u : TensorProduct R H H) :
    tensorPairAction R H H H u ((1 : H) ⊗ₜ[R] (1 : H)) = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | tmul a b =>
    simp [tensorPairAction, lsmulLin]

private theorem cocommutative_iff_flip_intertwines
    (R H : Type) [CommRing R] [Ring H] [Bialgebra R H] :
    IsCocommutative R H ↔
      ∀ (M N : Type) [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
        [AddCommGroup N] [Module R N] [Module H N] [IsScalarTower R H N]
        (h : H) (t : TensorProduct R M N),
        TensorProduct.comm R M N (bialgTensorAction R H M N h t) =
          bialgTensorAction R H N M h (TensorProduct.comm R M N t) := by
  constructor
  · intro hcocomm M N _ _ _ _ _ _ _ _ h t
    unfold bialgTensorAction
    rw [tensorPairAction_comm_natural, hcocomm h]
  · intro hflip h
    have hreg := hflip H H h ((1 : H) ⊗ₜ[R] (1 : H))
    unfold bialgTensorAction at hreg
    simpa only [tensorPairAction_one_tmul_one, TensorProduct.comm_tmul] using hreg

private theorem map_comm_natural
    {R H₁ H₂ : Type} [CommRing R] [Ring H₁] [Ring H₂] [Algebra R H₁] [Algebra R H₂]
    (f : H₁ →ₗ[R] H₂) (u : TensorProduct R H₁ H₁) :
    TensorProduct.comm R H₂ H₂ (TensorProduct.map f f u) =
      TensorProduct.map f f (TensorProduct.comm R H₁ H₁ u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | tmul a b => simp

private theorem bialgIso_preserves_cocommutative
    (R H₁ H₂ : Type) [CommRing R] [Ring H₁] [Ring H₂]
    (B₁ : Bialgebra R H₁) (B₂ : Bialgebra R H₂)
    (φ : @AlgEquiv R H₁ H₂ _ _ _ B₁.toAlgebra B₂.toAlgebra)
    (hiso : IsBialgIso B₁ B₂ φ) :
    @IsCocommutative R H₁ _ _ B₁ ↔ @IsCocommutative R H₂ _ _ B₂ := by
  let _ : Algebra R H₁ := B₁.toAlgebra
  let _ : Algebra R H₂ := B₂.toAlgebra
  have hmap_inj : Function.Injective (TensorProduct.map φ.toLinearMap φ.toLinearMap) := by
    intro u v huv
    have hcomp : ∀ w : TensorProduct R H₁ H₁,
        TensorProduct.map φ.symm.toLinearMap φ.symm.toLinearMap
          (TensorProduct.map φ.toLinearMap φ.toLinearMap w) = w := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w₁ w₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | tmul a b => simp
    calc u = TensorProduct.map φ.symm.toLinearMap φ.symm.toLinearMap
              (TensorProduct.map φ.toLinearMap φ.toLinearMap u) := (hcomp u).symm
      _ = TensorProduct.map φ.symm.toLinearMap φ.symm.toLinearMap
              (TensorProduct.map φ.toLinearMap φ.toLinearMap v) := by rw [huv]
      _ = v := hcomp v
  constructor
  · intro hc₁ h₂
    have h1 := hc₁ (φ.symm h₂)
    have h2 := congrArg (TensorProduct.map φ.toLinearMap φ.toLinearMap) h1
    rw [← map_comm_natural] at h2
    have hi := hiso (φ.symm h₂)
    rw [AlgEquiv.apply_symm_apply] at hi
    rw [hi] at h2
    exact h2
  · intro hc₂ h₁
    apply hmap_inj
    rw [← map_comm_natural, hiso h₁]
    exact hc₂ (φ h₁)

private def basis3 (i : Fin 3) : Fin 3 → ℚ :=
  fun j => if i = j then 1 else 0

private theorem basis3_decomp (f : Fin 3 → ℚ) :
    ∑ i : Fin 3, f i • basis3 i = f := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basis3]
  have hsum : ∑ i : Fin 3, f i * (if i = j then (1 : ℚ) else 0) =
      ∑ i : Fin 3, if i = j then f i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i = j <;> simp [h]
  rw [hsum, Finset.sum_ite_eq']
  simp

private theorem basis3_sum_one : ∑ i : Fin 3, basis3 i = (1 : Fin 3 → ℚ) := by
  simpa only [Pi.one_apply, one_smul] using basis3_decomp (1 : Fin 3 → ℚ)

private theorem basis3_mul (i j : Fin 3) :
    basis3 i * basis3 j = if i = j then basis3 i else 0 := by
  ext k
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k <;> simp [basis3, hik]
  · by_cases hik : i = k
    · subst hik; simp [basis3, hij, Ne.symm hij]
    · simp [basis3, hij, hik]

private def monoidDualComul (m : Fin 3 → Fin 3 → Fin 3) :
    (Fin 3 → ℚ) →ₗ[ℚ] TensorProduct ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) where
  toFun f := ∑ i : Fin 3, ∑ j : Fin 3, f (m i j) • (basis3 i ⊗ₜ[ℚ] basis3 j)
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' q f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

private def monoidDualCounit : (Fin 3 → ℚ) →ₗ[ℚ] ℚ where
  toFun f := f 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def mComm (x y : Fin 3) : Fin 3 := x + y

private def mNonComm (x y : Fin 3) : Fin 3 :=
  if x = 0 then y else x

private theorem witness_two_bialgebras :
    ∃ (B₁ B₂ : Bialgebra ℚ (Fin 3 → ℚ)),
      @IsCocommutative ℚ (Fin 3 → ℚ) _ _ B₁ ∧
      ¬ @IsCocommutative ℚ (Fin 3 → ℚ) _ _ B₂ ∧
      ∀ φ : @AlgEquiv ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) _ _ _ B₁.toAlgebra B₂.toAlgebra,
        ¬ IsBialgIso B₁ B₂ φ := by
  let alg3 : Algebra ℚ (Fin 3 → ℚ) :=
    { algebraMap :=
        { toFun := fun q _ => q
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      commutes' := fun _ _ => mul_comm _ _
      smul_def' := fun _ _ => rfl }
  let monoidDualBialgebra (m : Fin 3 → Fin 3 → Fin 3)
      (h0l : ∀ x, m 0 x = x) (h0r : ∀ x, m x 0 = x)
      (hassoc : ∀ x y z, m (m x y) z = m x (m y z)) :
      Bialgebra ℚ (Fin 3 → ℚ) :=
    letI : Algebra ℚ (Fin 3 → ℚ) := alg3
    letI cs : CoalgebraStruct ℚ (Fin 3 → ℚ) :=
      { comul := monoidDualComul m
        counit := monoidDualCounit }
    letI co : Coalgebra ℚ (Fin 3 → ℚ) :=
      { toCoalgebraStruct := cs
        coassoc := by
          apply LinearMap.ext
          intro f
          change (TensorProduct.assoc ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) (Fin 3 → ℚ))
              (LinearMap.rTensor (Fin 3 → ℚ) (monoidDualComul m) (monoidDualComul m f)) =
            LinearMap.lTensor (Fin 3 → ℚ) (monoidDualComul m) (monoidDualComul m f)
          simp only [monoidDualComul, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
                     LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
                     TensorProduct.tmul_sum, TensorProduct.smul_tmul']
          have hL : ∀ i j : Fin 3,
              (TensorProduct.assoc ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) (Fin 3 → ℚ))
                ((f (m i j) • ∑ a : Fin 3, ∑ b : Fin 3,
                  (basis3 i (m a b) • basis3 a) ⊗ₜ[ℚ] basis3 b) ⊗ₜ[ℚ] basis3 j) =
              ∑ a : Fin 3, ∑ b : Fin 3,
                if i = m a b then f (m i j) • (basis3 a ⊗ₜ[ℚ] (basis3 b ⊗ₜ[ℚ] basis3 j)) else 0 := by
            intro i j
            rw [← TensorProduct.smul_tmul', map_smul, TensorProduct.sum_tmul, map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [TensorProduct.sum_tmul, map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [TensorProduct.assoc_tmul]
            by_cases h : i = m a b <;> simp [basis3, h]
          have hR : ∀ i j : Fin 3,
              ∑ b : Fin 3, ∑ c : Fin 3,
                (f (m i j) • basis3 i) ⊗ₜ[ℚ] ((basis3 j (m b c) • basis3 b) ⊗ₜ[ℚ] basis3 c) =
              ∑ b : Fin 3, ∑ c : Fin 3,
                if j = m b c then f (m i j) • (basis3 i ⊗ₜ[ℚ] (basis3 b ⊗ₜ[ℚ] basis3 c)) else 0 := by
            intro i j
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
            rw [← TensorProduct.smul_tmul']
            by_cases h : j = m b c <;> simp [basis3, h]
          simp only [hL, hR]
          have hLHS :
              ∑ x : Fin 3, ∑ y : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
                (if x = m a b then f (m x y) • (basis3 a ⊗ₜ[ℚ] (basis3 b ⊗ₜ[ℚ] basis3 y)) else 0) =
              ∑ a : Fin 3, ∑ b : Fin 3, ∑ y : Fin 3,
                f (m (m a b) y) • (basis3 a ⊗ₜ[ℚ] (basis3 b ⊗ₜ[ℚ] basis3 y)) := by
            calc ∑ x : Fin 3, ∑ y : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
                  (if x = m a b then f (m x y) • (basis3 a ⊗ₜ[ℚ] (basis3 b ⊗ₜ[ℚ] basis3 y)) else 0)
                = ∑ y : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Fin 3,
                  (if x = m a b then f (m x y) • (basis3 a ⊗ₜ[ℚ] (basis3 b ⊗ₜ[ℚ] basis3 y)) else 0) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun y _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ y : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
                  f (m (m a b) y) • (basis3 a ⊗ₜ[ℚ] (basis3 b ⊗ₜ[ℚ] basis3 y)) := by
                  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ =>
                    Finset.sum_congr rfl fun b _ => ?_
                  rw [Finset.sum_ite_eq']
                  simp
              _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ y : Fin 3,
                  f (m (m a b) y) • (basis3 a ⊗ₜ[ℚ] (basis3 b ⊗ₜ[ℚ] basis3 y)) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          have hRHS :
              ∑ a : Fin 3, ∑ y : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
                (if y = m b c then f (m a y) • (basis3 a ⊗ₜ[ℚ] (basis3 b ⊗ₜ[ℚ] basis3 c)) else 0) =
              ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
                f (m a (m b c)) • (basis3 a ⊗ₜ[ℚ] (basis3 b ⊗ₜ[ℚ] basis3 c)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            calc ∑ y : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
                  (if y = m b c then f (m a y) • (basis3 a ⊗ₜ[ℚ] (basis3 b ⊗ₜ[ℚ] basis3 c)) else 0)
                = ∑ b : Fin 3, ∑ c : Fin 3, ∑ y : Fin 3,
                  (if y = m b c then f (m a y) • (basis3 a ⊗ₜ[ℚ] (basis3 b ⊗ₜ[ℚ] basis3 c)) else 0) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
              _ = ∑ b : Fin 3, ∑ c : Fin 3,
                  f (m a (m b c)) • (basis3 a ⊗ₜ[ℚ] (basis3 b ⊗ₜ[ℚ] basis3 c)) := by
                  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
                  rw [Finset.sum_ite_eq']
                  simp
          rw [hLHS, hRHS]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => by rw [hassoc]
        rTensor_counit_comp_comul := by
          apply LinearMap.ext
          intro f
          change LinearMap.rTensor (Fin 3 → ℚ) monoidDualCounit (monoidDualComul m f) =
            (1 : ℚ) ⊗ₜ[ℚ] f
          simp only [monoidDualComul, monoidDualCounit, LinearMap.coe_mk, AddHom.coe_mk,
                     map_sum, map_smul, LinearMap.rTensor_tmul]
          have hinner : ∀ i : Fin 3,
              ∑ j : Fin 3, f (m i j) • (basis3 i 0 ⊗ₜ[ℚ] basis3 j) =
              if i = 0 then (1 : ℚ) ⊗ₜ[ℚ] f else 0 := by
            intro i
            by_cases hi : i = 0
            · subst hi
              have hstep : ∀ j : Fin 3,
                  f (m 0 j) • (basis3 0 0 ⊗ₜ[ℚ] basis3 j) = (1 : ℚ) ⊗ₜ[ℚ] (f j • basis3 j) := by
                intro j
                rw [h0l j, TensorProduct.tmul_smul]
                simp [basis3]
              simp only [ite_true, hstep, ← TensorProduct.tmul_sum, basis3_decomp]
            · simp [basis3, hi]
          simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        lTensor_counit_comp_comul := by
          apply LinearMap.ext
          intro f
          change LinearMap.lTensor (Fin 3 → ℚ) monoidDualCounit (monoidDualComul m f) =
            f ⊗ₜ[ℚ] (1 : ℚ)
          simp only [monoidDualComul, monoidDualCounit, LinearMap.coe_mk, AddHom.coe_mk,
                     map_sum, map_smul, LinearMap.lTensor_tmul]
          rw [Finset.sum_comm]
          have hinner : ∀ j : Fin 3,
              ∑ i : Fin 3, f (m i j) • (basis3 i ⊗ₜ[ℚ] basis3 j 0) =
              if j = 0 then f ⊗ₜ[ℚ] (1 : ℚ) else 0 := by
            intro j
            by_cases hj : j = 0
            · subst hj
              have hstep : ∀ i : Fin 3,
                  f (m i 0) • (basis3 i ⊗ₜ[ℚ] basis3 0 0) = (f i • basis3 i) ⊗ₜ[ℚ] (1 : ℚ) := by
                intro i
                rw [h0r i, TensorProduct.smul_tmul']
                simp [basis3]
              simp only [ite_true, hstep, ← TensorProduct.sum_tmul, basis3_decomp]
            · simp [basis3, hj]
          simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true] }
    { toAlgebra := alg3
      toCoalgebra := co
      counit_one := rfl
      mul_compr₂_counit := by
        apply LinearMap.ext
        intro f
        apply LinearMap.ext
        intro g
        rfl
      comul_one := by
        change ∑ i : Fin 3, ∑ j : Fin 3, (1 : ℚ) • (basis3 i ⊗ₜ[ℚ] basis3 j) =
          (1 : Fin 3 → ℚ) ⊗ₜ[ℚ] (1 : Fin 3 → ℚ)
        simp only [one_smul, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, basis3_sum_one]
      mul_compr₂_comul := by
        apply LinearMap.ext
        intro f
        apply LinearMap.ext
        intro g
        change ∑ i : Fin 3, ∑ j : Fin 3, (f (m i j) * g (m i j)) • (basis3 i ⊗ₜ[ℚ] basis3 j) =
          (∑ i : Fin 3, ∑ j : Fin 3, f (m i j) • (basis3 i ⊗ₜ[ℚ] basis3 j)) *
          (∑ i' : Fin 3, ∑ j' : Fin 3, g (m i' j') • (basis3 i' ⊗ₜ[ℚ] basis3 j'))
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        have houter : ∀ i' : Fin 3,
            (f (m i j) • (basis3 i ⊗ₜ[ℚ] basis3 j)) *
              (∑ j' : Fin 3, g (m i' j') • (basis3 i' ⊗ₜ[ℚ] basis3 j')) =
            if i = i' then (f (m i j) * g (m i j)) • (basis3 i ⊗ₜ[ℚ] basis3 j) else 0 := by
          intro i'
          rw [Finset.mul_sum]
          have hinner : ∀ j' : Fin 3,
              (f (m i j) • (basis3 i ⊗ₜ[ℚ] basis3 j)) * (g (m i' j') • (basis3 i' ⊗ₜ[ℚ] basis3 j')) =
              if i = i' then (if j = j' then (f (m i j) * g (m i j)) • (basis3 i ⊗ₜ[ℚ] basis3 j) else 0) else 0 := by
            intro j'
            rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, basis3_mul i i', basis3_mul j j']
            by_cases hi : i = i'
            · subst hi
              by_cases hj : j = j'
              · subst hj; simp
              · simp [hj]
            · simp [hi]
          simp only [hinner]
          by_cases hi : i = i'
          · simp [hi, Finset.sum_ite_eq]
          · simp [hi]
        simp only [houter, Finset.sum_ite_eq, Finset.mem_univ, ite_true] }
  let B₁ : Bialgebra ℚ (Fin 3 → ℚ) :=
    monoidDualBialgebra mComm (fun x => zero_add x) (fun x => add_zero x)
      (fun x y z => add_assoc x y z)
  let B₂ : Bialgebra ℚ (Fin 3 → ℚ) :=
    monoidDualBialgebra mNonComm
      (fun x => by simp [mNonComm])
      (fun x => by by_cases hx : x = 0 <;> simp [mNonComm, hx])
      (fun x y z => by by_cases hx : x = 0 <;> simp [mNonComm, hx])
  have hc₁ : @IsCocommutative ℚ (Fin 3 → ℚ) _ _ B₁ := by
    intro f
    change TensorProduct.comm ℚ (Fin 3 → ℚ) (Fin 3 → ℚ)
      (∑ i : Fin 3, ∑ j : Fin 3, f (mComm i j) • (basis3 i ⊗ₜ[ℚ] basis3 j)) =
      ∑ i : Fin 3, ∑ j : Fin 3, f (mComm i j) • (basis3 i ⊗ₜ[ℚ] basis3 j)
    simp only [map_sum, map_smul, TensorProduct.comm_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [show mComm i j = mComm j i from add_comm i j]
  have hnc₂ : ¬ @IsCocommutative ℚ (Fin 3 → ℚ) _ _ B₂ := by
    intro hc₂
    have h1 := hc₂ (basis3 1)
    let eval12 : TensorProduct ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) →ₗ[ℚ] ℚ :=
      TensorProduct.lift
        { toFun := fun f =>
            { toFun := fun g => f 1 * g 2
              map_add' := fun g₁ g₂ => by simp [mul_add]
              map_smul' := fun q g => by simp [mul_left_comm] }
          map_add' := fun f₁ f₂ => by apply LinearMap.ext; intro g; simp [add_mul]
          map_smul' := fun q f => by apply LinearMap.ext; intro g; simp [mul_assoc] }
    have hev := congrArg eval12 h1
    change eval12 (TensorProduct.comm ℚ (Fin 3 → ℚ) (Fin 3 → ℚ)
        (∑ i : Fin 3, ∑ j : Fin 3, basis3 1 (mNonComm i j) • (basis3 i ⊗ₜ[ℚ] basis3 j))) =
      eval12 (∑ i : Fin 3, ∑ j : Fin 3, basis3 1 (mNonComm i j) • (basis3 i ⊗ₜ[ℚ] basis3 j)) at hev
    simp only [map_sum, map_smul, TensorProduct.comm_tmul, eval12, TensorProduct.lift.tmul,
               LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at hev
    simp [basis3, mNonComm] at hev
  refine ⟨B₁, B₂, hc₁, hnc₂, fun φ hiso => ?_⟩
  exact hnc₂ ((bialgIso_preserves_cocommutative ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) B₁ B₂ φ hiso).mp hc₁)

theorem OMA.solution : type_of% @OMA.S_mo_434961.main :=
  ⟨algEquiv_module_hom_iff, cocommutative_iff_flip_intertwines,
   bialgIso_preserves_cocommutative, witness_two_bialgebras⟩
