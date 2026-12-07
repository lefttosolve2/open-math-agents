import OMAStatements.S_mo_487945

/-!
For truncation length one the pointed quotient is the residue field with
distinguished element zero. For the second question, X admits a companion
precisely when π annihilates its kernel and cokernel. Once one companion
exists, subtracting it identifies all companions with linear maps from the
cokernel of X to its kernel.
-/
namespace OMA.R_mo_487945_R1

open OMA.S_mo_487945
universe u v

theorem pointed_count_congr {R S : Type*} [CommRing R] [CommRing S]
    {π : R} {ρ : S} {m h r : ℕ} (f : Fin r → MvPolynomial (Fin (h + 1)) ℤ)
    (e : UniformizerQuotient π m ≃+* UniformizerQuotient ρ m)
    (he : e (Ideal.Quotient.mk _ π) = Ideal.Quotient.mk _ ρ) :
    polynomialSolutionCount π m f = polynomialSolutionCount ρ m f := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.piCongrRight fun _ : Fin h => e.toEquiv)
  intro x
  apply forall_congr'
  intro i
  rw [← e.map_eq_zero_iff]
  rw [← RingEquiv.coe_toRingHom, MvPolynomial.hom_eval₂]
  have hc : e.toRingHom.comp (Int.castRingHom _) = Int.castRingHom _ := Subsingleton.elim _ _
  have hv : (fun j => e (Fin.lastCases (Ideal.Quotient.mk _ π) x j)) =
      Fin.lastCases (Ideal.Quotient.mk _ ρ) (fun k => e (x k)) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [he]
  change (f i).eval₂ (e.toRingHom.comp (Int.castRingHom _)) _ = 0 ↔ _
  simp only [hc, hv, RingEquiv.coe_toRingHom]
  rfl

theorem residue_count_congr {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    {π : R} {ρ : S} (hπ : Irreducible π) (hρ : Irreducible ρ)
    {p h r : ℕ} (hp : p.Prime) (hR : Nat.card (IsLocalRing.ResidueField R) = p)
    (hS : Nat.card (IsLocalRing.ResidueField S) = p)
    (f : Fin r → MvPolynomial (Fin (h+1)) ℤ) :
    polynomialSolutionCount π 1 f = polynomialSolutionCount ρ 1 f := by
  classical
  let : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (hR.trans_ne hp.ne_zero)
  let : Finite (IsLocalRing.ResidueField S) := Nat.finite_of_card_ne_zero (hS.trans_ne hp.ne_zero)
  let := Fintype.ofFinite (IsLocalRing.ResidueField R)
  let := Fintype.ofFinite (IsLocalRing.ResidueField S)
  let e : IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField S := FiniteField.ringEquivOfCardEq
    (by simpa only [← Nat.card_eq_fintype_card] using hR.trans hS.symm)
  let er : UniformizerQuotient π 1 ≃+* IsLocalRing.ResidueField R :=
    Ideal.quotEquivOfEq (by simpa only [pow_one] using hπ.maximalIdeal_eq.symm)
  let es : UniformizerQuotient ρ 1 ≃+* IsLocalRing.ResidueField S :=
    Ideal.quotEquivOfEq (by simpa only [pow_one] using hρ.maximalIdeal_eq.symm)
  apply pointed_count_congr f ((er.trans e).trans es.symm)
  have h0π : Ideal.Quotient.mk (Ideal.span {π^1}) π = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span (by simp))
  have h0ρ : Ideal.Quotient.mk (Ideal.span {ρ^1}) ρ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span (by simp))
  rw [h0π, h0ρ, map_zero]

theorem exists_companion_iff {R M : Type*} [CommRing R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] {π : R} (hp : Irreducible π) (X : Module.End R M) :
    (∃ Y : Module.End R M, X * Y = π • 1 ∧ Y * X = π • 1) ↔
      (∀ k ∈ X.ker, π • k = 0) ∧ (∀ v : M, π • v ∈ X.range) := by
  constructor
  · rintro ⟨Y, hXY, hYX⟩
    constructor
    · intro k hk
      have h : Y (X k) = π • k := LinearMap.congr_fun hYX k
      rw [show X k = 0 from hk, map_zero] at h
      exact h.symm
    · exact fun v => ⟨Y v, LinearMap.congr_fun hXY v⟩
  · rintro ⟨hK, hI⟩
    let L : Submodule R (M × M) :=
      (X.comp (LinearMap.snd R M M) - π • LinearMap.fst R M M).ker
    have memL (v w : M) : (v,w) ∈ L ↔ X w = π • v := sub_eq_zero
    let d : M →ₗ[R] L := (X.prod (π • LinearMap.id)).codRestrict L
      (fun a => (memL _ _).mpr (X.map_smul π a))
    let fst : L →ₗ[R] M := (LinearMap.fst R M M).comp L.subtype
    let snd : L →ₗ[R] M := (LinearMap.snd R M M).comp L.subtype
    let j : X.ker →ₗ[R] L := ((0 : X.ker →ₗ[R] M).prod X.ker.subtype).codRestrict L
      (fun k => (memL _ _).mpr (by simp))
    let Q := L ⧸ d.range
    have killed (z : Q) : π • z = 0 := by
      refine Submodule.Quotient.induction_on d.range z fun t => ?_
      change Submodule.Quotient.mk (π • t) = (0 : Q)
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨snd t, Subtype.ext (Prod.ext ?_ rfl)⟩
      exact (memL _ _).mp t.property
    have ht : Submodule.torsionBy R Q π = ⊤ := eq_top_iff.mpr fun z _ => killed z
    have hs : IsSemisimpleModule R (Submodule.torsionBy R Q π) :=
      Submodule.isSemisimple_torsionBy_of_irreducible hp
    rw [ht] at hs
    let : IsSemisimpleModule R Q := Submodule.topEquiv.isSemisimpleModule_iff.mp hs
    let i : X.ker →ₗ[R] Q := d.range.mkQ.comp j
    have hi : Function.Injective i := by
      apply (LinearMap.ker_eq_bot).mp
      apply eq_bot_iff.mpr
      intro k hk
      have hk' : Submodule.Quotient.mk (j k) = (0 : Q) := hk
      obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp hk'
      have hXa : X a = 0 := congrArg fst ha
      have hπa : π • a = k.val := congrArg snd ha
      exact Subtype.ext (hπa.symm.trans (hK a hXa))
    obtain ⟨retract, hret⟩ := IsSemisimpleModule.extension_property i hi
      (LinearMap.id : X.ker →ₗ[R] X.ker)
    let C : L →ₗ[R] M := snd - X.ker.subtype.comp (retract.comp d.range.mkQ)
    have descend : fst.ker ≤ C.ker := by
      intro t ht
      have fst0 : t.val.1 = 0 := ht
      have hsnd : X t.val.2 = 0 := by simpa [fst0] using (memL _ _).mp t.property
      let k : X.ker := ⟨t.val.2, hsnd⟩
      have htj : t = j k := Subtype.ext (Prod.ext fst0 rfl)
      rw [htj]
      change k.val - (retract (i k)).val = 0
      rw [show retract (i k) = k from LinearMap.congr_fun hret k, sub_self]
    have surj : Function.Surjective fst := by
      intro v
      obtain ⟨w, hw⟩ := hI v
      exact ⟨⟨(v,w), (memL _ _).mpr hw⟩, rfl⟩
    let Y : Module.End R M := (fst.ker.liftQ C descend).comp
      (fst.quotKerEquivOfSurjective surj).symm.toLinearMap
    have hY (t : L) : Y (fst t) = C t := by
      change fst.ker.liftQ C descend ((fst.quotKerEquivOfSurjective surj).symm (fst t)) = _
      rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
      rfl
    refine ⟨Y, LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_⟩
    · obtain ⟨t, rfl⟩ := surj v
      change X (Y (fst t)) = π • fst t
      rw [hY]
      change X (snd t - (retract (d.range.mkQ t)).val) = _
      rw [map_sub, show X (retract (d.range.mkQ t)).val = 0 from (retract _).property, sub_zero]
      exact (memL _ _).mp t.property
    · change Y (fst (d v)) = π • v
      rw [hY]
      change π • v - (retract (d.range.mkQ (d v))).val = π • v
      have hz : d.range.mkQ (d v) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩
      simp [hz]

theorem companion_fiber {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (X c Y₀ : Module.End R M) (h₀ : X * Y₀ = c ∧ Y₀ * X = c) :
    Nonempty ({Y : Module.End R M // X * Y = c ∧ Y * X = c} ≃
      ((M ⧸ X.range) →ₗ[R] X.ker)) := by
  let annihilators := {D : Module.End R M // X * D = 0 ∧ D * X = 0}
  let translate : {Y : Module.End R M // X * Y = c ∧ Y * X = c} ≃ annihilators := {
    toFun := fun Y => ⟨Y.val - Y₀, by simp [mul_sub, sub_mul, Y.property.1, Y.property.2, h₀.1, h₀.2]⟩
    invFun := fun D => ⟨D.val + Y₀, by simp [mul_add, add_mul, D.property.1, D.property.2, h₀.1, h₀.2]⟩
    left_inv := fun _ => Subtype.ext (sub_add_cancel _ _)
    right_inv := fun _ => Subtype.ext (add_sub_cancel_right _ _) }
  let descend (D : annihilators) : (M ⧸ X.range) →ₗ[R] X.ker :=
    X.range.liftQ (D.val.codRestrict X.ker (fun x => LinearMap.congr_fun D.property.1 x))
      (by
        rintro _ ⟨x, rfl⟩
        exact Subtype.ext (LinearMap.congr_fun D.property.2 x))
  let ascend (f : (M ⧸ X.range) →ₗ[R] X.ker) : annihilators :=
    ⟨X.ker.subtype.comp (f.comp X.range.mkQ), by
      constructor
      · apply LinearMap.ext
        intro x
        exact (f (X.range.mkQ x)).property
      · apply LinearMap.ext
        intro x
        have hz : X.range.mkQ (X x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
        change (f (X.range.mkQ (X x))).val = 0
        simp [hz]⟩
  refine ⟨translate.trans ⟨descend, ascend, ?_, ?_⟩⟩
  · intro D
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rfl
  · intro f
    apply LinearMap.ext
    intro z
    exact Submodule.Quotient.induction_on X.range z (fun _ => rfl)

theorem companion_count {R : Type*} [CommRing R] [IsPrincipalIdealRing R] {n : ℕ}
    (π : R) (hπ : Irreducible π) (shape : n.Partition) :
    let M := PartitionModule π shape
    let E := Module.End R M
    endomorphismPairCount π shape =
      Nat.card (Σ X : {X : E // (∀ k ∈ X.ker, π • k = 0) ∧ (∀ v : M, π • v ∈ X.range)},
        ((M ⧸ X.val.range) →ₗ[R] X.val.ker)) := by
  classical
  dsimp only
  let M := PartitionModule π shape
  let E := Module.End R M
  let P (X Y : E) := X * Y = π • 1 ∧ Y * X = π • 1
  have admissible (X : E) := exists_companion_iff hπ X
  apply Nat.card_congr
  apply (Equiv.subtypeProdEquivSigmaSubtype P).trans
  apply (Equiv.sigmaSubtypeEquivOfSubset (fun X => {Y // P X Y})
    (fun X => (∀ k ∈ X.ker, π • k = 0) ∧ (∀ v : M, π • v ∈ X.range))
    (fun X Y => (admissible X).mp ⟨Y.val, Y.property⟩)).symm.trans
  apply Equiv.sigmaCongrRight
  intro X
  have hY := (admissible X.val).mpr X.property
  exact (companion_fiber X.val (π • 1) hY.choose hY.choose_spec).some

/-- Separate two elements by their reductions modulo powers of the maximal
ideal. With finite residue field this embeds the ring into a countable
product of finite sets. -/
theorem dvr_small (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)] : Small.{0} R := by
  let I := IsLocalRing.maximalIdeal R
  have (n : ℕ) : Finite (R ⧸ I ^ n) :=
    IsLocalRing.finite_quotient_iff.mpr ⟨n, le_rfl⟩
  apply small_of_injective (f := fun x : R => fun n : ℕ => Ideal.Quotient.mk (I ^ n) x)
  intro x y h
  apply sub_eq_zero.mp
  have hm : x-y ∈ ⨅ n : ℕ, I^n := Ideal.mem_iInf.mpr fun n =>
    (Ideal.Quotient.eq.mp (congrFun h n))
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing I Ideal.IsPrime.ne_top'] at hm
  exact hm

theorem quotient_transport {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (π : R) (m : ℕ) :
    ∃ f : UniformizerQuotient π m ≃+* UniformizerQuotient (e π) m,
      ∀ r : R, f (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (e r) := by
  refine ⟨Ideal.quotientEquiv _ _ e ?_, fun _ => rfl⟩
  simp [Ideal.map_span, Set.image_singleton]

theorem pair_transport {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (π : R) {n : ℕ} (shape : n.Partition) :
    endomorphismPairCount π shape = endomorphismPairCount (e π) shape := by
  choose f hf using quotient_transport e π
  let parts := shape.parts.sort (· ≤ ·)
  let := RingHomInvPair.of_ringEquiv e
  let := RingHomInvPair.of_ringEquiv_symm e
  let F : PartitionModule π shape ≃ₛₗ[(e : R →+* S)] PartitionModule (e π) shape := {
    toEquiv := Equiv.piCongrRight fun i : Fin parts.length => (f (parts.get i)).toEquiv
    map_add' := fun x y => funext fun i => (f (parts.get i)).map_add _ _
    map_smul' := by
      intro r x
      funext i
      change f (parts.get i) ((Ideal.Quotient.mk _ r) * x i) =
        (Ideal.Quotient.mk _ (e r)) * f (parts.get i) (x i)
      rw [map_mul, hf] }
  let g := F.conjRingEquiv
  have hs : g (π • 1) = e π • 1 := by
    apply LinearMap.ext
    intro x
    change F (π • F.symm x) = e π • x
    rw [F.map_smulₛₗ, F.apply_symm_apply]
    rfl
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (g.toEquiv.prodCongr g.toEquiv)
  intro z
  change (_ ∧ _) ↔ (g z.1 * g z.2 = e π • 1 ∧ g z.2 * g z.1 = e π • 1)
  rw [← hs, ← map_mul, ← map_mul, g.injective.eq_iff, g.injective.eq_iff]

/-- A small copy preserves the pointed polynomial counts and the ordered
endomorphism-pair counts for all truncations and partitions at once. -/
theorem exists_small_model {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : Irreducible π) {q : ℕ} (hq : q ≠ 0)
    (hc : Nat.card (IsLocalRing.ResidueField R) = q) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : IsDiscreteValuationRing S) (ρ : S),
      Irreducible ρ ∧ Nat.card (IsLocalRing.ResidueField S) = q ∧
      (∀ {h r : ℕ} (f : Fin r → MvPolynomial (Fin (h + 1)) ℤ) (m : ℕ),
        polynomialSolutionCount π m f = polynomialSolutionCount ρ m f) ∧
      (∀ {n : ℕ} (shape : n.Partition), endomorphismPairCount π shape = endomorphismPairCount ρ shape) := by
  classical
  let : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (hc.trans_ne hq)
  let : Small.{0} R := dvr_small R
  let S := Shrink.{0} R
  let e : R ≃+* S := (Shrink.ringEquiv R).symm
  let : IsDiscreteValuationRing S := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  refine ⟨S, inferInstance, inferInstance, inferInstance, e π, (MulEquiv.irreducible_iff e).mpr hπ, ?_, ?_, ?_⟩
  · let k : IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField S :=
      Ideal.quotientEquiv _ _ e (IsLocalRing.map_ringEquiv_maximalIdeal e).symm
    exact (Nat.card_congr k.toEquiv).symm.trans hc
  · intro h r f m
    obtain ⟨g, hg⟩ := quotient_transport e π m
    exact pointed_count_congr f g (hg π)
  · exact fun shape => pair_transport e π shape

def H1 : Prop :=
  ∀ (h r : ℕ) (f : Fin r → MvPolynomial (Fin (h + 1)) ℤ) (m : ℕ), 1 < m →
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p →
      ∀ (R S : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] (π : R) (ρ : S),
        Irreducible π → Irreducible ρ →
        Nat.card (IsLocalRing.ResidueField R) = p →
        Nat.card (IsLocalRing.ResidueField S) = p →
        polynomialSolutionCount π m f = polynomialSolutionCount ρ m f

def H2 : Prop :=
  ∀ (q : ℕ), IsPrimePow q → ∀ (n : ℕ) (partition : n.Partition),
    ∀ (R S : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] (π : R) (ρ : S),
      Irreducible π → Irreducible ρ →
      Nat.card (IsLocalRing.ResidueField R) = q →
      Nat.card (IsLocalRing.ResidueField S) = q →
      Nat.card (Σ X : {X : Module.End R (PartitionModule π partition) //
          (∀ k ∈ X.ker, π • k = 0) ∧ (∀ v : PartitionModule π partition, π • v ∈ X.range)},
          ((PartitionModule π partition ⧸ X.val.range) →ₗ[R] X.val.ker)) = Nat.card (Σ X : {X : Module.End S (PartitionModule ρ partition) //
          (∀ k ∈ X.ker, ρ • k = 0) ∧ (∀ v : PartitionModule ρ partition, ρ • v ∈ X.range)},
          ((PartitionModule ρ partition ⧸ X.val.range) →ₗ[S] X.val.ker))

theorem main : H1 → H2 → type_of% @OMA.S_mo_487945.main := by
  intro h₁ h₂
  constructor
  · intro h r f m hm
    by_cases hm' : 1 < m
    · obtain ⟨B,hB⟩ := h₁ h r f m hm'
      refine ⟨B, ?_⟩
      intro p hp hBp R S _ _ _ _ _ _ π ρ hπ hρ hR hS
      obtain ⟨A, _, _, _, a, ha, hA, hAc, _⟩ := exists_small_model π hπ hp.ne_zero hR
      obtain ⟨B', _, _, _, b, hb, hB', hBc, _⟩ := exists_small_model ρ hρ hp.ne_zero hS
      exact (hAc f m).trans ((hB p hp hBp A B' a b ha hb hA hB').trans (hBc f m).symm)
    · obtain rfl : m = 1 := by omega
      refine ⟨0, ?_⟩
      intro p hp _ R S _ _ _ _ _ _ π ρ hπ hρ hR hS
      exact residue_count_congr hπ hρ hp hR hS f
  · intro q hq n partition R S _ _ _ _ _ _ π ρ hπ hρ hR hS
    obtain ⟨A, _, _, _, a, ha, hA, _, hAc⟩ := exists_small_model π hπ hq.ne_zero hR
    obtain ⟨B, _, _, _, b, hb, hB, _, hBc⟩ := exists_small_model ρ hρ hq.ne_zero hS
    refine (hAc partition).trans (Eq.trans ?_ (hBc partition).symm)
    rw [companion_count a ha, companion_count b hb]
    exact h₂ q hq n partition A B a b ha hb hA hB

end OMA.R_mo_487945_R1
