import OMAStatements.S_mo_87893

open scoped TensorProduct
open OMA.S_mo_87893

namespace OMA.Mo87893

variable {k H X Y : Type} [CommRing k] [Ring H] [Algebra k H]
  [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
  [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y]
  (B : CoPoissonBialgebra k H)

private theorem delta_algebraMap (r : k) (u : X ⊗[k] Y) :
    actTensor (B.Δ (algebraMap k H r)) u = r • u := by
  rw [B.Δ.commutes, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply]
  have h := congrArg UndefTensor.val (one_smul H (⟨u⟩ : UndefTensor B X Y))
  change actTensor (B.Δ 1) u = u at h
  rw [map_one] at h
  rw [h]

private theorem pi_algebraMap (r : k) : B.π (algebraMap k H r) = 0 := by
  have h := B.leibniz 1 1
  simp only [mul_one, map_one, one_mul] at h
  have hz : B.π 1 = 0 := by
    exact add_left_cancel (show B.π 1 + B.π 1 = B.π 1 + 0 by simpa only [add_zero] using h.symm)
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hz, smul_zero]

private theorem comm_act (p : H ⊗[k] H) (u : X ⊗[k] Y) :
    TensorProduct.comm k X Y (actTensor p u) =
      actTensor (TensorProduct.comm k H H p) (TensorProduct.comm k X Y u) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [actTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.map_tmul, TensorProduct.comm_tmul]
    | add u v hu hv => simp only [map_add, hu, hv]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

end OMA.Mo87893

open OMA.Mo87893

theorem OMA.solution : type_of% @OMA.S_mo_87893.main := by
  intro k H _ _ _ B X Y _ _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext u
    change (⟨0, 0⟩ : DeformedTensor B X Y) = 0
    rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v huv
      cases u
      cases v
      cases congrArg DeformedTensor.snd huv
      rfl
    · intro u
      exact ⟨⟨u.val, 0⟩, rfl⟩
    · ext e
      constructor
      · rintro ⟨u, rfl⟩
        exact LinearMap.mem_ker.mpr rfl
      · intro he
        have h : e.fst = 0 := congrArg UndefTensor.val (LinearMap.mem_ker.mp he)
        exact ⟨⟨e.snd⟩, congrArg (fun x => DeformedTensor.mk x e.snd) h.symm⟩
    · refine ⟨{
        toFun := fun u => ⟨u.val, 0⟩
        map_add' := fun u v => congrArg (DeformedTensor.mk (u.val + v.val)) (zero_add 0).symm
        map_smul' := fun r u => congrArg (DeformedTensor.mk (r • u.val)) (smul_zero r).symm
      }, fun u => rfl⟩
  · constructor
    · rintro ⟨s, hs⟩
      have hfst (u : X ⊗[k] Y) : (s ⟨u⟩).fst = u :=
        congrArg UndefTensor.val (hs ⟨u⟩)
      refine ⟨{
        toFun := fun u => -(s ⟨u⟩).snd
        map_add' := fun u v => by
          have h := congrArg DeformedTensor.snd (s.map_add ⟨u⟩ ⟨v⟩)
          change (s ⟨u + v⟩).snd = (s ⟨u⟩).snd + (s ⟨v⟩).snd at h
          rw [h, neg_add]
        map_smul' := fun r u => by
          have h := congrArg DeformedTensor.snd (s.map_smul (algebraMap k H r) ⟨u⟩)
          change (s ⟨actTensor (B.Δ (algebraMap k H r)) u⟩).snd =
            actTensor (B.Δ (algebraMap k H r)) (s ⟨u⟩).snd +
              actTensor (B.π (algebraMap k H r)) (s ⟨u⟩).fst at h
          rw [delta_algebraMap, delta_algebraMap, pi_algebraMap, map_zero,
            LinearMap.zero_apply, add_zero] at h
          change -(s ⟨r • u⟩).snd = r • -(s ⟨u⟩).snd
          rw [h, smul_neg]
      }, ?_⟩
      intro a u
      have h := congrArg DeformedTensor.snd (s.map_smul a ⟨u⟩)
      change (s ⟨actTensor (B.Δ a) u⟩).snd =
        actTensor (B.Δ a) (s ⟨u⟩).snd + actTensor (B.π a) (s ⟨u⟩).fst at h
      rw [hfst] at h
      change actTensor (B.π a) u =
        actTensor (B.Δ a) (-(s ⟨u⟩).snd) - -(s ⟨actTensor (B.Δ a) u⟩).snd
      rw [map_neg, h]
      abel
    · rintro ⟨σ, hσ⟩
      refine ⟨{
        toFun := fun u => ⟨u.val, -σ u.val⟩
        map_add' := fun u v => by
          change DeformedTensor.mk (u.val + v.val) (-σ (u.val + v.val)) =
            ⟨u.val + v.val, -σ u.val + -σ v.val⟩
          rw [map_add, neg_add]
        map_smul' := fun a u => by
          change DeformedTensor.mk (actTensor (B.Δ a) u.val) (-σ (actTensor (B.Δ a) u.val)) =
            ⟨actTensor (B.Δ a) u.val,
              actTensor (B.Δ a) (-σ u.val) + actTensor (B.π a) u.val⟩
          congr 1
          rw [map_neg, hσ]
          abel
      }, fun u => rfl⟩
  · let c := TensorProduct.comm k X Y
    let p : baerPullback B X Y →ₗ[H] UndefTensor B X Y :=
      (deformedProj B X Y).comp ((LinearMap.fst H _ _).comp (baerPullback B X Y).subtype)
    have hp : baerAntiDiag B X Y ≤ LinearMap.ker p := by
      intro e he
      obtain ⟨w, hw⟩ := he
      apply LinearMap.mem_ker.mpr
      change deformedProj B X Y e.1.1 = 0
      rw [congrArg Prod.fst hw]
      rfl
    let raw (u : UndefTensor B X Y) : baerPullback B X Y :=
      ⟨(⟨u.val, 0⟩, ⟨c u.val, 0⟩), rfl⟩
    let q := (baerAntiDiag B X Y).mkQ
    let s : UndefTensor B X Y →ₗ[H] BaerSum B X Y :=
      { toFun := fun u => q (raw u)
        map_add' := fun u v => by
          have h : raw (u + v) = raw u + raw v := by
            apply Subtype.ext
            change (DeformedTensor.mk (u.val + v.val) 0,
              DeformedTensor.mk (c (u.val + v.val)) 0) =
              (⟨u.val + v.val, 0 + 0⟩, ⟨c u.val + c v.val, 0 + 0⟩)
            rw [map_add, zero_add, zero_add]
          rw [h, map_add]
        map_smul' := fun a u => by
          change q (raw (a • u)) = a • q (raw u)
          rw [← map_smul]
          symm
          apply (Submodule.Quotient.eq _).mpr
          refine ⟨⟨actTensor (B.π a) u.val⟩, ?_⟩
          have hd : c (actTensor (B.Δ a) u.val) = actTensor (B.Δ a) (c u.val) := by
            rw [show c (actTensor (B.Δ a) u.val) =
              actTensor (TensorProduct.comm k H H (B.Δ a)) (c u.val) from comm_act _ _, B.cocomm]
          have hc : c (actTensor (B.π a) u.val) = -actTensor (B.π a) (c u.val) := by
            rw [show c (actTensor (B.π a) u.val) =
              actTensor (TensorProduct.comm k H H (B.π a)) (c u.val) from comm_act _ _,
              B.skew, map_neg, LinearMap.neg_apply]
          change (DeformedTensor.mk
              (actTensor (B.Δ a) u.val - actTensor (B.Δ a) u.val)
              (actTensor (B.Δ a) 0 + actTensor (B.π a) u.val - 0),
            DeformedTensor.mk (actTensor (B.Δ a) (c u.val) - c (actTensor (B.Δ a) u.val))
              (actTensor (B.Δ a) 0 + actTensor (B.π a) (c u.val) - 0)) =
            (⟨0, actTensor (B.π a) u.val⟩, ⟨-0, -c (actTensor (B.π a) u.val)⟩)
          simp [hd, hc] }
    exact ⟨(baerAntiDiag B X Y).liftQ p hp, s, fun e => rfl, fun u => rfl⟩
