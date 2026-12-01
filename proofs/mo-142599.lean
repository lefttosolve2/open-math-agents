import OMAStatements.S_mo_142599

open scoped TensorProduct
open OMA.S_mo_142599

namespace OMA_mo_142599_Proof

section
variable (k R S : Type) [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

private lemma ext_tmul_smul (X : Pair k R S) (r : R) (s : S) (z : TProd k R S X) :
    (r ⊗ₜ[k] s : R ⊗[k] S) • z = leftAct k R S X r (rightAct k R S X s z) := by
  let _ : Module S (X.1.carrier ⊗[k] X.2.carrier) :=
    (TensorProduct.comm k X.1.carrier X.2.carrier).toAddEquiv.module S
  let _ : Module R (X.1.carrier ⊗[k] X.2.carrier) := TensorProduct.leftModule
  induction z using TensorProduct.induction_on with
  | zero => simp [leftAct, rightAct]
  | tmul a b =>
    change r • (s • (a ⊗ₜ[k] b)) = _
    simp only [leftAct, rightAct, TensorProduct.map_tmul, LinearMap.id_apply, scalarMap,
      LinearMap.coe_mk, AddHom.coe_mk]
    have ht (s : S) (a : X.1.carrier) (b : X.2.carrier) :
        s • (a ⊗ₜ[k] b) = a ⊗ₜ[k] (s • b) := by
      change (TensorProduct.comm k X.1.carrier X.2.carrier).symm
        (s • (TensorProduct.comm k X.1.carrier X.2.carrier) (a ⊗ₜ[k] b)) = _
      simp only [TensorProduct.comm_tmul, TensorProduct.smul_tmul', TensorProduct.comm_symm_tmul]
    rw [ht, TensorProduct.smul_tmul']
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

private lemma leftAct_eq_smul (X : Pair k R S) (r : R) (z : TProd k R S X) :
    leftAct k R S X r z = (r ⊗ₜ[k] (1 : S) : R ⊗[k] S) • z := by
  rw [ext_tmul_smul]
  have hr1 : rightAct k R S X 1 z = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp [rightAct]
    | tmul a b => simp [rightAct, scalarMap]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [hr1]

private lemma rightAct_eq_smul (X : Pair k R S) (s : S) (z : TProd k R S X) :
    rightAct k R S X s z = ((1 : R) ⊗ₜ[k] s : R ⊗[k] S) • z := by
  rw [ext_tmul_smul]
  have hl1 : leftAct k R S X 1 (rightAct k R S X s z) = rightAct k R S X s z := by
    induction rightAct k R S X s z using TensorProduct.induction_on with
    | zero => simp [leftAct]
    | tmul a b => simp [leftAct, scalarMap]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [hl1]

private lemma ext_smul_left (X : Pair k R S) (c : k) (r : R) (s : S) (z : TProd k R S X) :
    ((c • r) ⊗ₜ[k] s : R ⊗[k] S) • z = c • ((r ⊗ₜ[k] s : R ⊗[k] S) • z) := by
  rw [ext_tmul_smul, ext_tmul_smul]
  induction rightAct k R S X s z using TensorProduct.induction_on with
  | zero => simp [leftAct]
  | tmul a b =>
    simp only [leftAct, TensorProduct.map_tmul, LinearMap.id_apply, scalarMap,
      LinearMap.coe_mk, AddHom.coe_mk, smul_assoc, TensorProduct.smul_tmul']
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

private lemma ext_smul_right (X : Pair k R S) (c : k) (r : R) (s : S) (z : TProd k R S X) :
    (r ⊗ₜ[k] (c • s) : R ⊗[k] S) • z = c • ((r ⊗ₜ[k] s : R ⊗[k] S) • z) := by
  rw [← TensorProduct.smul_tmul, ext_smul_left]

private def freeFP (T : Type) [CommRing T] [Algebra k T] (n : ℕ) : FP k T where
  carrier := Fin n → T
  addGroup := inferInstance
  rMod := inferInstance
  kMod := inferInstance
  scalarTower := inferInstance
  finitePresentation := inferInstance

private lemma exists_surj_from_free {T : Type} [CommRing T] [Algebra k T] (M : FP k T) :
    ∃ (n : ℕ) (a : (freeFP k T n).carrier →ₗ[T] M.carrier), Function.Surjective a := by
  let _ : Module.FinitePresentation T M.carrier := M.finitePresentation
  have _ : Module.Finite T M.carrier := inferInstance
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := T) (M := M.carrier)
  refine ⟨n, Fintype.linearCombination T v, ?_⟩
  intro y
  have hy : y ∈ LinearMap.range (Fintype.linearCombination T v) := by
    rw [Fintype.range_linearCombination, hv]
    trivial
  exact hy

private lemma diag_surj {X Y : Pair k R S}
    (a : X.1.carrier →ₗ[R] Y.1.carrier) (b : X.2.carrier →ₗ[S] Y.2.carrier)
    (ha : Function.Surjective a) (hb : Function.Surjective b) :
    Function.Surjective (Arrow.diagonal (k := k) (R := R) (S := S) a b) := by
  intro y
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul y₁ y₂ =>
    obtain ⟨x₁, rfl⟩ := ha y₁
    obtain ⟨x₂, rfl⟩ := hb y₂
    refine ⟨x₁ ⊗ₜ[k] x₂, ?_⟩
    change TensorProduct.map (a.restrictScalars k) (b.restrictScalars k) (x₁ ⊗ₜ[k] x₂) = _
    simp
  | add y₁ y₂ hy₁ hy₂ =>
    obtain ⟨x₁, rfl⟩ := hy₁
    obtain ⟨x₂, rfl⟩ := hy₂
    exact ⟨x₁ + x₂, map_add _ _ _⟩

private def freeLiftLin {X : Pair k R S} {n m : ℕ} (x : Fin n → Fin m → TProd k R S X) :
    TProd k R S (freeFP k R n, freeFP k S m) →ₗ[k] TProd k R S X :=
  TensorProduct.lift
    { toFun := fun (u : Fin n → R) =>
        { toFun := fun (v : Fin m → S) =>
            ∑ i : Fin n, ∑ j : Fin m, ((u i) ⊗ₜ[k] (v j) : R ⊗[k] S) • x i j
          map_add' := fun v₁ v₂ => by
            change (∑ i : Fin n, ∑ j : Fin m, ((u i) ⊗ₜ[k] (v₁ j + v₂ j) : R ⊗[k] S) • x i j) =
              (∑ i : Fin n, ∑ j : Fin m, ((u i) ⊗ₜ[k] (v₁ j) : R ⊗[k] S) • x i j) +
              (∑ i : Fin n, ∑ j : Fin m, ((u i) ⊗ₜ[k] (v₂ j) : R ⊗[k] S) • x i j)
            simp only [TensorProduct.tmul_add, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            change (∑ i : Fin n, ∑ j : Fin m, ((u i) ⊗ₜ[k] (c • v j) : R ⊗[k] S) • x i j) =
              c • ∑ i : Fin n, ∑ j : Fin m, ((u i) ⊗ₜ[k] (v j) : R ⊗[k] S) • x i j
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            exact ext_smul_right k R S X c (u i) (v j) (x i j) }
      map_add' := fun u₁ u₂ => by
        ext v
        change (∑ i : Fin n, ∑ j : Fin m, ((u₁ i + u₂ i) ⊗ₜ[k] (v j) : R ⊗[k] S) • x i j) =
          (∑ i : Fin n, ∑ j : Fin m, ((u₁ i) ⊗ₜ[k] (v j) : R ⊗[k] S) • x i j) +
          (∑ i : Fin n, ∑ j : Fin m, ((u₂ i) ⊗ₜ[k] (v j) : R ⊗[k] S) • x i j)
        simp only [TensorProduct.add_tmul, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext v
        change (∑ i : Fin n, ∑ j : Fin m, ((c • u i) ⊗ₜ[k] (v j) : R ⊗[k] S) • x i j) =
          c • ∑ i : Fin n, ∑ j : Fin m, ((u i) ⊗ₜ[k] (v j) : R ⊗[k] S) • x i j
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact ext_smul_left k R S X c (u i) (v j) (x i j) }

private lemma freeLiftLin_tmul {X : Pair k R S} {n m : ℕ} (x : Fin n → Fin m → TProd k R S X)
    (u : (freeFP k R n).carrier) (v : (freeFP k S m).carrier) :
    freeLiftLin k R S x (u ⊗ₜ[k] v) =
      ∑ i : Fin n, ∑ j : Fin m, ((u i) ⊗ₜ[k] (v j) : R ⊗[k] S) • x i j := by
  change TensorProduct.lift _ (u ⊗ₜ[k] v) = _
  rw [TensorProduct.lift.tmul]
  rfl

private def freeLiftArrow {X : Pair k R S} {n m : ℕ} (x : Fin n → Fin m → TProd k R S X) :
    Arrow k R S (freeFP k R n, freeFP k S m) X :=
  mkArrow k R S (freeLiftLin k R S x)
    (by
      intro r z
      induction z using TensorProduct.induction_on with
      | zero => simp [leftAct]
      | tmul u v =>
        change freeLiftLin k R S x ((r • u) ⊗ₜ[k] v) =
          leftAct k R S X r (freeLiftLin k R S x (u ⊗ₜ[k] v))
        rw [freeLiftLin_tmul, freeLiftLin_tmul, leftAct_eq_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rfl
      | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂])
    (by
      intro s z
      induction z using TensorProduct.induction_on with
      | zero => simp [rightAct]
      | tmul u v =>
        change freeLiftLin k R S x (u ⊗ₜ[k] (s • v)) =
          rightAct k R S X s (freeLiftLin k R S x (u ⊗ₜ[k] v))
        rw [freeLiftLin_tmul, freeLiftLin_tmul, rightAct_eq_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rfl
      | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂])

private lemma free_eval_sum {T : Type} [CommRing T] [Algebra k T] {n : ℕ} {M : FP k T}
    (a : (freeFP k T n).carrier →ₗ[T] M.carrier) (u : Fin n → T) :
    ∑ i : Fin n, u i • a (Pi.single i 1) = a u := by
  let a' : (Fin n → T) →ₗ[T] M.carrier := a
  change ∑ i : Fin n, u i • a' (Pi.single i 1) = a' u
  have h1 : ∀ i : Fin n, u i • a' (Pi.single i 1) = a' (u i • Pi.single i 1) := fun i =>
    (map_smul a' (u i) (Pi.single i 1)).symm
  simp_rw [h1]
  rw [← map_sum]
  congr 1
  ext i'
  simp [Pi.single_apply]

private lemma freeLiftArrow_comp {X Y : Pair k R S} {n m : ℕ}
    (f : Arrow k R S X Y)
    (a : (freeFP k R n).carrier →ₗ[R] Y.1.carrier)
    (b : (freeFP k S m).carrier →ₗ[S] Y.2.carrier)
    (x : Fin n → Fin m → TProd k R S X)
    (hx : ∀ i j, f (x i j) = (a (Pi.single i 1)) ⊗ₜ[k] (b (Pi.single j 1))) :
    f.comp (freeLiftArrow k R S x) =
      Arrow.diagonal (k := k) (R := R) (S := S) (X := (freeFP k R n, freeFP k S m)) a b := by
  refine DFunLike.ext _ _ fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    change f (freeLiftLin k R S x (u ⊗ₜ[k] v)) = (a u) ⊗ₜ[k] (b v)
    rw [freeLiftLin_tmul, map_sum]
    have hterm : ∀ i j,
        f (((u i) ⊗ₜ[k] (v j) : R ⊗[k] S) • x i j) =
          (u i • a (Pi.single i 1)) ⊗ₜ[k] (v j • b (Pi.single j 1)) := by
      intro i j
      rw [map_smul, hx i j, ext_tmul_smul]
      simp only [leftAct, rightAct, TensorProduct.map_tmul, LinearMap.id_apply, scalarMap,
        LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [map_sum, hterm, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
    rw [free_eval_sum k a u, free_eval_sum k b v]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma good_of_eq {X Y : Pair k R S} {f g : Arrow k R S X Y}
    (h : f = g) (hg : @Good k R S _ _ _ _ _ X Y g) : @Good k R S _ _ _ _ _ X Y f :=
  h ▸ hg

private lemma solve_main {X Y : Pair k R S} (f : Arrow k R S X Y) (hf : Function.Surjective f) :
    @Good k R S _ _ _ _ _ X Y f := by
  obtain ⟨n, a, ha⟩ := exists_surj_from_free k Y.1
  obtain ⟨m, b, hb⟩ := exists_surj_from_free k Y.2
  choose x hx using fun (i : Fin n) (j : Fin m) =>
    hf ((a (Pi.single i 1)) ⊗ₜ[k] (b (Pi.single j 1)))
  have hdiag : @Good k R S _ _ _ _ _ (freeFP k R n, freeFP k S m) Y
      (Arrow.diagonal (k := k) (R := R) (S := S) (X := (freeFP k R n, freeFP k S m)) a b) :=
    @Good.diagonal k R S _ _ _ _ _ (freeFP k R n, freeFP k S m) Y a b
      (diag_surj k R S (X := (freeFP k R n, freeFP k S m)) a b ha hb)
  have hfg : @Good k R S _ _ _ _ _ (freeFP k R n, freeFP k S m) Y
      (f.comp (freeLiftArrow k R S x)) :=
    good_of_eq k R S (X := (freeFP k R n, freeFP k S m))
      (freeLiftArrow_comp k R S f a b x hx) hdiag
  exact @Good.cancel k R S _ _ _ _ _ X Y (freeFP k R n, freeFP k S m) f (freeLiftArrow k R S x) hfg

end

end OMA_mo_142599_Proof

theorem OMA.solution : type_of% @OMA.S_mo_142599.main :=
  fun k R S _ _ _ _ _ _ _ f hf => OMA_mo_142599_Proof.solve_main k R S f hf
