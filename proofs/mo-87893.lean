import OMAStatements.S_mo_87893

/-!
# Proof of MathOverflow 87893: Category of Modules over a coPoisson-Bialgebra

We prove all four parts of `OMA.S_mo_87893.main` constructively over an arbitrary commutative
ring `k` and arbitrary `H`-modules `X, Y` (without any flatness assumption):
1. `h ∘ h = 0` on `X[h] ⊗̂ Y[h]`.
2. Short exactness of `0 → X ⊗_k Y → X[h] ⊗̂ Y[h] → X ⊗_k Y → 0` in `H`-Mod and `k`-linear splitting.
3. Equivalence between `H`-linear splitting of `X[h] ⊗̂ Y[h]` and coboundary trivialization of the
   `1`-cocycle `a ↦ π(a) • (-)` via a `k`-linear endomorphism `σ` of `X ⊗_k Y`.
4. Canonical `H`-linear splitting of the Baer sum `E(X, Y) + b*(E(Y, X))`, witnessing
   antisymmetry `ε(X, Y) + ε(Y, X) = 0` in `Ext¹_H(X ⊗_k Y, X ⊗_k Y)`.
-/

namespace OMA.P_mo_87893

open OMA.S_mo_87893
open scoped TensorProduct

private lemma dt_ext {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    {B : CoPoissonBialgebra k H} {X Y : Type}
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y]
    {u v : DeformedTensor B X Y} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v := by
  cases u
  cases v
  simp only at h1 h2
  subst h1 h2
  rfl

private lemma pi_one {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) : B.π 1 = 0 := by
  have h := B.leibniz 1 1
  have hΔ1 : B.Δ 1 = 1 := map_one B.Δ
  rw [mul_one, hΔ1, one_mul, mul_one] at h
  have h1 : B.π 1 + B.π 1 = 0 + B.π 1 := by
    rw [zero_add]
    exact h.symm
  exact add_right_cancel h1

private lemma pi_algebraMap {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (r : k) : B.π (algebraMap k H r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, pi_one, smul_zero]

private lemma act_one {k H X Y : Type} [CommRing k] [Ring H] [Algebra k H]
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y]
    (u : X ⊗[k] Y) : actTensor (1 : H ⊗[k] H) u = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.one_def]
    simp only [actTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      TensorProduct.map_tmul, one_smul]
  | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private lemma act_algebraMap {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) {X Y : Type}
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y]
    (r : k) (u : X ⊗[k] Y) :
    actTensor (B.Δ (algebraMap k H r)) u = r • u := by
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, act_one]

private lemma comm_act {k H X Y : Type} [CommRing k] [Ring H] [Algebra k H]
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y]
    (p : H ⊗[k] H) (u : X ⊗[k] Y) :
    TensorProduct.comm k X Y (actTensor p u) =
      actTensor (TensorProduct.comm k H H p) (TensorProduct.comm k X Y u) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul a₁ a₂ =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [actTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.map_tmul, TensorProduct.comm_tmul]
    | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | add p₁ p₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]

private theorem part1 {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    (deformedH B X Y).comp (deformedH B X Y) = 0 := by
  apply LinearMap.ext
  intro u
  rfl

private theorem part2 {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    Function.Injective (deformedIncl B X Y) ∧
      Function.Surjective (deformedProj B X Y) ∧
      LinearMap.range (deformedIncl B X Y) = LinearMap.ker (deformedProj B X Y) ∧
      ∃ s : UndefTensor B X Y →ₗ[k] DeformedTensor B X Y,
        ∀ u : UndefTensor B X Y, deformedProj B X Y (s u) = u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v h
    cases u
    cases v
    exact congrArg UndefTensor.mk (congrArg DeformedTensor.snd h)
  · intro u
    exact ⟨⟨u.val, 0⟩, rfl⟩
  · ext u
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨v, rfl⟩
      rfl
    · intro hu
      refine ⟨⟨u.snd⟩, ?_⟩
      apply dt_ext
      · exact (congrArg UndefTensor.val hu).symm
      · rfl
  · refine ⟨{ toFun := fun u => ⟨u.val, 0⟩
              map_add' := fun _ _ => dt_ext rfl (add_zero 0).symm
              map_smul' := fun r _ => dt_ext rfl (smul_zero r).symm }, fun _ => rfl⟩

private theorem part3 {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    (∃ s : UndefTensor B X Y →ₗ[H] DeformedTensor B X Y,
        ∀ u : UndefTensor B X Y, deformedProj B X Y (s u) = u) ↔
      ∃ σ : (X ⊗[k] Y) →ₗ[k] (X ⊗[k] Y),
        ∀ (a : H) (u : X ⊗[k] Y),
          actTensor (B.π a) u =
            actTensor (B.Δ a) (σ u) - σ (actTensor (B.Δ a) u) := by
  constructor
  · rintro ⟨s, hs⟩
    have s_fst : ∀ u : UndefTensor B X Y, (s u).fst = u.val := fun u =>
      congrArg UndefTensor.val (hs u)
    refine ⟨{ toFun := fun u => -(s ⟨u⟩).snd
              map_add' := fun u v => by
                have hadd : (s ⟨u + v⟩).snd = (s ⟨u⟩).snd + (s ⟨v⟩).snd :=
                  congrArg DeformedTensor.snd (s.map_add ⟨u⟩ ⟨v⟩)
                rw [hadd, neg_add]
              map_smul' := fun r u => by
                have hsmul := congrArg DeformedTensor.snd (s.map_smul (algebraMap k H r) ⟨u⟩)
                have harg : (algebraMap k H r) • (⟨u⟩ : UndefTensor B X Y) = ⟨r • u⟩ :=
                  congrArg UndefTensor.mk (act_algebraMap B r u)
                rw [harg] at hsmul
                have hrhs : ((algebraMap k H r) • s ⟨u⟩).snd = r • (s ⟨u⟩).snd := by
                  change actTensor (B.Δ (algebraMap k H r)) (s ⟨u⟩).snd +
                      actTensor (B.π (algebraMap k H r)) (s ⟨u⟩).fst = r • (s ⟨u⟩).snd
                  rw [act_algebraMap, pi_algebraMap, map_zero, LinearMap.zero_apply, add_zero]
                rw [hrhs] at hsmul
                simp only [RingHom.id_apply, hsmul, smul_neg] }, ?_⟩
    intro a u
    have hsmul := congrArg DeformedTensor.snd (s.map_smul a ⟨u⟩)
    change (s ⟨actTensor (B.Δ a) u⟩).snd =
      actTensor (B.Δ a) (s ⟨u⟩).snd + actTensor (B.π a) (s ⟨u⟩).fst at hsmul
    rw [s_fst ⟨u⟩] at hsmul
    change actTensor (B.π a) u =
      actTensor (B.Δ a) (-(s ⟨u⟩).snd) - (-(s ⟨actTensor (B.Δ a) u⟩).snd)
    rw [map_neg, hsmul]
    abel
  · rintro ⟨σ, hσ⟩
    refine ⟨{ toFun := fun u => ⟨u.val, -σ u.val⟩
              map_add' := fun u v => by
                apply dt_ext
                · rfl
                · change -σ (u.val + v.val) = -σ u.val + -σ v.val
                  rw [map_add, neg_add]
              map_smul' := fun a u => by
                apply dt_ext
                · rfl
                · change -σ (actTensor (B.Δ a) u.val) =
                    actTensor (B.Δ a) (-σ u.val) + actTensor (B.π a) u.val
                  rw [map_neg, hσ a u.val]
                  abel }, fun _ => rfl⟩

private theorem part4 {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    ∃ (pBaer : BaerSum B X Y →ₗ[H] UndefTensor B X Y)
        (sBaer : UndefTensor B X Y →ₗ[H] BaerSum B X Y),
      (∀ e : baerPullback B X Y, pBaer (Submodule.Quotient.mk e) = deformedProj B X Y e.1.1) ∧
      (∀ u : UndefTensor B X Y, pBaer (sBaer u) = u) := by
  let pPre : baerPullback B X Y →ₗ[H] UndefTensor B X Y :=
    { toFun := fun e => deformedProj B X Y e.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpKer : baerAntiDiag B X Y ≤ LinearMap.ker pPre := by
    rintro e ⟨w, hw⟩
    change deformedProj B X Y e.1.1 = 0
    rw [congrArg Prod.fst hw]
    rfl
  let pBaer : BaerSum B X Y →ₗ[H] UndefTensor B X Y :=
    Submodule.liftQ (baerAntiDiag B X Y) pPre hpKer
  let mkLift : UndefTensor B X Y → baerPullback B X Y :=
    fun u => ⟨(⟨u.val, 0⟩, ⟨TensorProduct.comm k X Y u.val, 0⟩), rfl⟩
  let sBaer : UndefTensor B X Y →ₗ[H] BaerSum B X Y :=
    { toFun := fun u => Submodule.Quotient.mk (mkLift u)
      map_add' := fun u v => by
        change Submodule.Quotient.mk (mkLift (u + v)) =
          Submodule.Quotient.mk (mkLift u + mkLift v)
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext
        apply Prod.ext
        · exact dt_ext rfl (add_zero 0).symm
        · exact dt_ext (map_add (TensorProduct.comm k X Y) u.val v.val) (add_zero 0).symm
      map_smul' := fun a u => by
        change Submodule.Quotient.mk (mkLift (a • u)) =
          Submodule.Quotient.mk (a • mkLift u)
        rw [Submodule.Quotient.eq]
        refine ⟨⟨-actTensor (B.π a) u.val⟩, ?_⟩
        apply Prod.ext
        · apply dt_ext
          · change actTensor (B.Δ a) u.val - actTensor (B.Δ a) u.val = 0
            exact sub_self _
          · change 0 - (actTensor (B.Δ a) 0 + actTensor (B.π a) u.val) = -actTensor (B.π a) u.val
            rw [map_zero, zero_add, zero_sub]
        · apply dt_ext
          · change TensorProduct.comm k X Y (actTensor (B.Δ a) u.val) -
              actTensor (B.Δ a) (TensorProduct.comm k X Y u.val) = -0
            rw [comm_act, B.cocomm, sub_self, neg_zero]
          · change 0 - (actTensor (B.Δ a) 0 + actTensor (B.π a) (TensorProduct.comm k X Y u.val)) =
              -(TensorProduct.comm k X Y (-actTensor (B.π a) u.val))
            rw [map_zero, zero_add, zero_sub, map_neg, neg_neg, comm_act, B.skew, map_neg,
              LinearMap.neg_apply] }
  exact ⟨pBaer, sBaer, fun _ => rfl, fun _ => rfl⟩

end OMA.P_mo_87893

theorem OMA.solution : type_of% @OMA.S_mo_87893.main := by
  intro k H _ _ _ B X Y _ _ _ _ _ _ _ _
  exact ⟨OMA.P_mo_87893.part1 B X Y,
         OMA.P_mo_87893.part2 B X Y,
         OMA.P_mo_87893.part3 B X Y,
         OMA.P_mo_87893.part4 B X Y⟩
