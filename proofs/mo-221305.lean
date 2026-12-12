import OMAStatements.S_mo_221305

namespace OMA_mo_221305_Proof

open OMA.S_mo_221305
open scoped commutatorElement

noncomputable section

abbrev G0 : Type := Multiplicative ℤ_[3]
abbrev A0 : Type := Multiplicative ℤ

local instance instFact3 : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instTD3 : TotallyDisconnectedSpace ℤ_[3] := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_subsingleton]
  intro x y hy z hz
  by_contra hne
  have hcl : IsClopen (Metric.ball y (dist y z)) := IsUltrametricDist.isClopen_ball y (dist y z)
  have hy_ball : y ∈ Metric.ball y (dist y z) := Metric.mem_ball_self (dist_pos.mpr hne)
  have hz' : z ∈ connectedComponent y := (connectedComponent_eq hy).symm ▸ hz
  have hz_ball : z ∈ Metric.ball y (dist y z) := hcl.connectedComponent_subset hy_ball hz'
  exact absurd hz_ball (by simp [Metric.mem_ball, dist_comm])

local instance instT2G0 : T2Space G0 :=
  ⟨fun x y hxy => t2_separation (by exact fun h => hxy (congrArg Multiplicative.ofAdd h))⟩

local instance instTrivAct : MulDistribMulAction G0 A0 where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

lemma triv_smul (g : G0) (a : A0) : g • a = a := rfl

lemma open_stab (a : A0) : IsOpen {g : G0 | g • a = a} := by
  have : {g : G0 | g • a = a} = Set.univ := by ext g; simp [triv_smul]
  rw [this]
  exact isOpen_univ

lemma open_normal_pGroup (N : Subgroup G0) [N.Normal] (hN : IsOpen (N : Set G0)) :
    IsPGroup 3 (G0 ⧸ N) := by
  have h1 : (0 : ℤ_[3]) ∈ {x : ℤ_[3] | Multiplicative.ofAdd x ∈ N} := by
    simp [N.one_mem]
  have hopen : IsOpen {x : ℤ_[3] | Multiplicative.ofAdd x ∈ N} := hN
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
  let φ : G0 →* Multiplicative (ZMod (3 ^ k)) :=
    (PadicInt.toZModPow k : ℤ_[3] →+* ZMod (3 ^ k)).toAddMonoidHom.toMultiplicative
  have hker : φ.ker ≤ (QuotientGroup.mk' N).ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [QuotientGroup.coe_mk', QuotientGroup.eq_one_iff]
    change (PadicInt.toZModPow k) (Multiplicative.toAdd g) = 0 at hg
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hg
    suffices Multiplicative.toAdd g ∈ Metric.ball (0 : ℤ_[3]) ε from hball this
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt hg ?_
    have hpow : ((3 : ℕ) : ℝ) ^ (-(k : ℤ)) = (1 / 3 : ℝ) ^ k := by
      push_cast; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    exact hpow ▸ hk
  have hφ_surj : Function.Surjective φ := ZMod.ringHom_surjective (PadicInt.toZModPow k)
  let e : G0 ⧸ φ.ker ≃* Multiplicative (ZMod (3 ^ k)) :=
    QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
  let ψ : Multiplicative (ZMod (3 ^ k)) →* G0 ⧸ N :=
    (QuotientGroup.lift φ.ker (QuotientGroup.mk' N) hker).comp e.symm.toMonoidHom
  have hlift_surj : Function.Surjective (QuotientGroup.lift φ.ker (QuotientGroup.mk' N) hker) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨QuotientGroup.mk g, rfl⟩
  have hψ_surj : Function.Surjective ψ := hlift_surj.comp e.symm.surjective
  let e2 : Multiplicative (ZMod (3 ^ k)) ⧸ ψ.ker ≃* G0 ⧸ N :=
    QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
  have hcard : Nat.card (G0 ⧸ N) ∣ 3 ^ k := by
    rw [← Nat.card_zmod (3 ^ k)]
    change Nat.card (G0 ⧸ N) ∣ Nat.card (Multiplicative (ZMod (3 ^ k)))
    rw [← Nat.card_congr e2.toEquiv]
    exact Subgroup.card_quotient_dvd_card ψ.ker
  exact IsPGroup.of_card_dvd_pow hcard

lemma normMap_triv {subL subK : Subgroup G0} (hLK : subL ≤ subK)
    (hfin : Finite (subK ⧸ subL.subgroupOf subK)) (a : fixedSubgroup G0 A0 subL) :
    ((normMap G0 A0 hLK hfin a : fixedSubgroup G0 A0 subK) : A0) =
      (a : A0) ^ Nat.card (subK ⧸ subL.subgroupOf subK) := by
  let _ : Fintype (subK ⧸ subL.subgroupOf subK) := Fintype.ofFinite _
  change @Finset.prod (subK ⧸ subL.subgroupOf subK) A0 _ _ _ = _
  have hterm : ∀ q : subK ⧸ subL.subgroupOf subK,
      ((Quotient.out q : subK) : G0) • (a : A0) = (a : A0) := fun _ => rfl
  simp only [hterm, Finset.prod_const, Finset.card_univ]
  congr 1
  rw [← @Nat.card_eq_fintype_card (subK ⧸ subL.subgroupOf subK) (Fintype.ofFinite _)]

lemma classFieldAxiom_proof : ClassFieldAxiom G0 A0 := by
  intro subL subK hLK _ _ _ _ hfin
  let m : ℕ := Nat.card (subK ⧸ subL.subgroupOf subK)
  have hm_pos : 0 < m := @Nat.card_pos (subK ⧸ subL.subgroupOf subK) _ hfin
  constructor
  · let π : fixedSubgroup G0 A0 subK →* Multiplicative (ZMod m) :=
      { toFun := fun a => Multiplicative.ofAdd ((Multiplicative.toAdd (a : A0) : ℤ) : ZMod m)
        map_one' := by simp [ofAdd_zero]
        map_mul' := fun a b => by
          change Multiplicative.ofAdd ((Multiplicative.toAdd ((a : A0) * (b : A0)) : ℤ) : ZMod m) = _
          rw [toAdd_mul]
          simp [ofAdd_add] }
    have hπ_surj : Function.Surjective π := by
      intro y
      refine ⟨⟨Multiplicative.ofAdd ((Multiplicative.toAdd y).val : ℤ), fun _ _ => rfl⟩, ?_⟩
      change Multiplicative.ofAdd (((((Multiplicative.toAdd y).val : ℤ) : ZMod m))) = y
      simp [ofAdd_toAdd]
    have hπ_ker : π.ker = (normMap G0 A0 hLK hfin).range := by
      ext a
      rw [MonoidHom.mem_ker, MonoidHom.mem_range]
      simp only [π, MonoidHom.coe_mk, OneHom.coe_mk]
      change Multiplicative.ofAdd ((Multiplicative.toAdd (a : A0) : ℤ) : ZMod m) = 1 ↔ _
      rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨⟨Multiplicative.ofAdd q, fun _ _ => rfl⟩, Subtype.ext ?_⟩
        rw [normMap_triv]
        change Multiplicative.ofAdd ((m : ℤ) * q) = (a : A0)
        rw [← hq, ofAdd_toAdd]
      · rintro ⟨b, rfl⟩
        refine ⟨Multiplicative.toAdd (b : A0), ?_⟩
        rw [normMap_triv]
        change Multiplicative.toAdd ((b : A0) ^ m) = (m : ℤ) * Multiplicative.toAdd (b : A0)
        simp [toAdd_pow]
    let e := QuotientGroup.quotientKerEquivOfSurjective π hπ_surj
    let e' := QuotientGroup.quotientMulEquivOfEq hπ_ker
    rw [Nat.card_congr (e'.symm.trans e).toEquiv]
    change Nat.card (ZMod m) = m
    exact Nat.card_zmod m
  · have hker_bot : (normMap G0 A0 hLK hfin).ker = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      rw [MonoidHom.mem_ker] at ha
      apply Subtype.ext
      have h0 : ((normMap G0 A0 hLK hfin a : fixedSubgroup G0 A0 subK) : A0) = 1 :=
        congrArg Subtype.val ha
      rw [normMap_triv] at h0
      have hm0 : m * Multiplicative.toAdd (a : A0) = 0 := by
        simpa [toAdd_pow] using congrArg Multiplicative.toAdd h0
      have ha0 : Multiplicative.toAdd (a : A0) = 0 :=
        (mul_eq_zero.mp hm0).resolve_left (by omega)
      change (a : A0) = 1
      rw [← ofAdd_toAdd (a : A0), ha0]
      rfl
    have hsub : Subsingleton ((normMap G0 A0 hLK hfin).ker ⧸
        (augSubgroup G0 A0 hLK).subgroupOf (normMap G0 A0 hLK hfin).ker) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨⟨a, ha⟩, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨⟨b, hb⟩, rfl⟩ := QuotientGroup.mk_surjective y
      rw [hker_bot] at ha hb
      subst ha; subst hb; rfl
    exact Nat.card_unique

def d0 : G0 →* Multiplicative ℤ_[3] := MonoidHom.id _

def v0 : fixedSubgroup G0 A0 ⊤ →* Multiplicative ℤ_[3] where
  toFun a := Multiplicative.ofAdd ((Multiplicative.toAdd (a : A0) : ℤ) : ℤ_[3])
  map_one' := by simp [ofAdd_zero]
  map_mul' a b := by
    change Multiplicative.ofAdd ((Multiplicative.toAdd ((a : A0) * (b : A0)) : ℤ) : ℤ_[3]) = _
    rw [toAdd_mul]
    simp [ofAdd_add]

lemma v0_inj : Function.Injective v0 := by
  intro a b hab
  apply Subtype.ext
  have h1 : ((Multiplicative.toAdd (a : A0) : ℤ) : ℤ_[3]) =
      ((Multiplicative.toAdd (b : A0) : ℤ) : ℤ_[3]) :=
    Multiplicative.ofAdd.injective hab
  have h2 : Multiplicative.toAdd (a : A0) = Multiplicative.toAdd (b : A0) :=
    Int.cast_injective h1
  exact Multiplicative.toAdd.injective h2

def invV0 (y : v0.range) : fixedSubgroup G0 A0 ⊤ :=
  Classical.choose (MonoidHom.mem_range.mp y.2)

lemma v0_invV0 (y : v0.range) : v0 (invV0 y) = y.1 :=
  Classical.choose_spec (MonoidHom.mem_range.mp y.2)

lemma henselian_v0 : IsHenselianPValuation 3 G0 A0 d0 v0 := by
  refine ⟨fun m => ⟨⟨Multiplicative.ofAdd m, fun _ _ => rfl⟩, rfl⟩, fun r => ?_, fun subK hK hfin => ?_⟩
  · let ψ : v0.range →* Multiplicative (ZMod (3 ^ r)) :=
      { toFun := fun y =>
          Multiplicative.ofAdd ((Multiplicative.toAdd (invV0 y).1 : ℤ) : ZMod (3 ^ r))
        map_one' := by
          have hc : invV0 1 = 1 :=
            v0_inj ((v0_invV0 1).trans (map_one v0).symm)
          simp [hc, ofAdd_zero]
        map_mul' := fun y₁ y₂ => by
          have hc : invV0 (y₁ * y₂) = invV0 y₁ * invV0 y₂ := by
            apply v0_inj
            rw [map_mul]
            exact (v0_invV0 (y₁ * y₂)).trans
              (congrArg₂ (· * ·) (v0_invV0 y₁).symm (v0_invV0 y₂).symm)
          change Multiplicative.ofAdd ((Multiplicative.toAdd (invV0 (y₁ * y₂)).1 : ℤ) : ZMod (3 ^ r)) = _
          rw [hc]
          have hmul : (invV0 y₁ * invV0 y₂ : fixedSubgroup G0 A0 ⊤).1 =
              (invV0 y₁).1 * (invV0 y₂).1 := rfl
          rw [hmul, toAdd_mul]
          simp [ofAdd_add] }
    have hψ_surj : Function.Surjective ψ := by
      intro z
      refine ⟨⟨v0 ⟨Multiplicative.ofAdd (Multiplicative.toAdd z).val, fun _ _ => rfl⟩,
        ⟨_, rfl⟩⟩, ?_⟩
      have hc : invV0 ⟨v0 ⟨Multiplicative.ofAdd (Multiplicative.toAdd z).val, fun _ _ => rfl⟩,
          ⟨_, rfl⟩⟩ = ⟨Multiplicative.ofAdd (Multiplicative.toAdd z).val, fun _ _ => rfl⟩ :=
        v0_inj (v0_invV0 _)
      change Multiplicative.ofAdd ((Multiplicative.toAdd (invV0 _).1 : ℤ) : ZMod (3 ^ r)) = z
      rw [hc]
      simp [ofAdd_toAdd]
    have hψ_ker : ψ.ker =
        MonoidHom.range (zpowGroupHom ((3 ^ r : ℕ) : ℤ) : v0.range →* v0.range) := by
      ext y
      rw [MonoidHom.mem_ker, MonoidHom.mem_range]
      simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk]
      change Multiplicative.ofAdd
        ((Multiplicative.toAdd (invV0 y).1 : ℤ) : ZMod (3 ^ r)) = 1 ↔ _
      rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨⟨v0 ⟨Multiplicative.ofAdd q, fun _ _ => rfl⟩, ⟨_, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        change (v0 ⟨Multiplicative.ofAdd q, fun _ _ => rfl⟩) ^ ((3 ^ r : ℕ) : ℤ) = y.1
        rw [← map_zpow, ← v0_invV0 y]
        congr 1
        apply Subtype.ext
        change (Multiplicative.ofAdd q) ^ ((3 ^ r : ℕ) : ℤ) = (invV0 y).1
        rw [← ofAdd_zsmul, zsmul_eq_mul]
        calc Multiplicative.ofAdd ((↑((3 ^ r : ℕ) : ℤ)) * q)
            = Multiplicative.ofAdd (Multiplicative.toAdd (invV0 y).1) := by
                congr 1; push_cast at hq ⊢; exact hq.symm
          _ = (invV0 y).1 := ofAdd_toAdd _
      · rintro ⟨u, rfl⟩
        refine ⟨Multiplicative.toAdd (invV0 u).1, ?_⟩
        have hch : invV0 ((zpowGroupHom ((3 ^ r : ℕ) : ℤ) : v0.range →* v0.range) u) =
            invV0 u ^ ((3 ^ r : ℕ) : ℤ) := by
          apply v0_inj
          rw [map_zpow]
          exact (v0_invV0 _).trans
            (congrArg (· ^ ((3 ^ r : ℕ) : ℤ)) (v0_invV0 u).symm)
        rw [hch]
        change Multiplicative.toAdd ((invV0 u).1 ^ ((3 ^ r : ℕ) : ℤ)) = _
        rw [toAdd_zpow, zsmul_eq_mul]
        push_cast
        rfl
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hψ_ker).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)⟩
  · ext y
    have hidx : (Subgroup.map d0 subK).index = Nat.card ((⊤ : Subgroup G0) ⧸ subK.subgroupOf ⊤) := by
      have hm : Subgroup.map d0 subK = subK := by
        ext g; simp [d0]
      rw [hm, Subgroup.index_eq_card]
      let eQuot : (G0 ⧸ subK) ≃ ((⊤ : Subgroup G0) ⧸ subK.subgroupOf ⊤) :=
        Equiv.ofBijective
          (Quotient.map' (fun g : G0 => (⟨g, trivial⟩ : (⊤ : Subgroup G0))) fun g₁ g₂ h => by
            rw [QuotientGroup.leftRel_apply] at h ⊢; exact h)
          ⟨fun q₁ q₂ h => by
             obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
             obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
             change QuotientGroup.mk (⟨a, trivial⟩ : (⊤ : Subgroup G0)) =
               QuotientGroup.mk (⟨b, trivial⟩ : (⊤ : Subgroup G0)) at h
             rw [QuotientGroup.eq] at h ⊢
             exact h,
           fun q => by
             obtain ⟨⟨g, _⟩, rfl⟩ := QuotientGroup.mk_surjective q
             exact ⟨QuotientGroup.mk g, rfl⟩⟩
      exact Nat.card_congr eQuot
    rw [hidx]
    simp only [Subgroup.mem_map, MonoidHom.mem_range]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      let a' : fixedSubgroup G0 A0 ⊤ := ⟨(a : A0), fun _ _ => rfl⟩
      refine ⟨v0 a', ⟨a', rfl⟩, ?_⟩
      change (v0 a') ^ (Nat.card ((⊤ : Subgroup G0) ⧸ subK.subgroupOf ⊤) : ℤ) =
        v0 (normMap G0 A0 (le_top : subK ≤ ⊤) hfin a)
      rw [← map_zpow]
      congr 1
      apply Subtype.ext
      rw [normMap_triv]
      rfl
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      let a' : fixedSubgroup G0 A0 subK := ⟨(a : A0), fun _ _ => rfl⟩
      refine ⟨normMap G0 A0 (le_top : subK ≤ ⊤) hfin a', ⟨a', rfl⟩, ?_⟩
      change v0 (normMap G0 A0 (le_top : subK ≤ ⊤) hfin a') =
        (v0 a) ^ (Nat.card ((⊤ : Subgroup G0) ⧸ subK.subgroupOf ⊤) : ℤ)
      rw [← map_zpow]
      congr 1
      apply Subtype.ext
      rw [normMap_triv]
      rfl

def rho0 : fixedSubgroup G0 A0 ⊤ →* TopologicalAbelianization G0 :=
  (QuotientGroup.mk' (commutator G0).topologicalClosure).comp v0

lemma norm_res_rho0 : IsNormResidueSymbol 3 G0 A0 d0 continuous_id v0 rho0 := by
  constructor
  · intro a
    rw [rho0, MonoidHom.comp_apply, QuotientGroup.coe_mk', QuotientGroup.lift_mk']
    rfl
  · intro N hNopen hNnorm hNab hfin
    have : N.Normal := hNnorm
    have hleN : (commutator G0).topologicalClosure ≤ (QuotientGroup.mk' N).ker :=
      (QuotientGroup.ker_mk' N).symm ▸
        (commutator G0).topologicalClosure_minimal
          (Subgroup.commutator_le.mpr fun g₁ _ g₂ _ => by
            rw [← QuotientGroup.eq_one_iff]
            change QuotientGroup.mk' N ⁅g₁, g₂⁆ = 1
            rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
            exact hNab _ _)
          (N.isClosed_of_isOpen hNopen)
    let recN : fixedSubgroup G0 A0 ⊤ →* G0 ⧸ N :=
      (QuotientGroup.lift (commutator G0).topologicalClosure (QuotientGroup.mk' N) hleN).comp rho0
    have hrecN : ∀ a : fixedSubgroup G0 A0 ⊤, recN a = QuotientGroup.mk' N (v0 a) :=
      fun _ => rfl
    have hsurj : Function.Surjective recN := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      let x := Multiplicative.toAdd g
      let S : Set ℤ_[3] := {y : ℤ_[3] | Multiplicative.ofAdd (-x + y) ∈ N}
      have hSopen : IsOpen S := by
        have hN' : IsOpen {z : ℤ_[3] | Multiplicative.ofAdd z ∈ N} := hNopen
        exact hN'.preimage (continuous_const.add continuous_id)
      have hSne : S.Nonempty := ⟨x, by simp [S, N.one_mem]⟩
      obtain ⟨n, hn⟩ := PadicInt.denseRange_natCast.exists_mem_open hSopen hSne
      refine ⟨⟨Multiplicative.ofAdd (n : ℤ), fun _ _ => rfl⟩, ?_⟩
      rw [hrecN, QuotientGroup.coe_mk']
      change QuotientGroup.mk (Multiplicative.ofAdd ((n : ℤ) : ℤ_[3])) = QuotientGroup.mk g
      rw [QuotientGroup.eq]
      change (Multiplicative.ofAdd ((n : ℤ) : ℤ_[3]))⁻¹ * g ∈ N
      simpa [S, x] using N.inv_mem hn
    refine ⟨hsurj, ?_⟩
    let m : ℕ := Nat.card ((⊤ : Subgroup G0) ⧸ N.subgroupOf ⊤)
    have hcard_eq : Nat.card (G0 ⧸ N) = m := by
      let eQuot : (G0 ⧸ N) ≃ ((⊤ : Subgroup G0) ⧸ N.subgroupOf ⊤) :=
        Equiv.ofBijective
          (Quotient.map' (fun g : G0 => (⟨g, trivial⟩ : (⊤ : Subgroup G0))) fun g₁ g₂ h => by
            rw [QuotientGroup.leftRel_apply] at h ⊢; exact h)
          ⟨fun q₁ q₂ h => by
             obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
             obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
             change QuotientGroup.mk (⟨a, trivial⟩ : (⊤ : Subgroup G0)) =
               QuotientGroup.mk (⟨b, trivial⟩ : (⊤ : Subgroup G0)) at h
             rw [QuotientGroup.eq] at h ⊢
             exact h,
           fun q => by
             obtain ⟨⟨g, _⟩, rfl⟩ := QuotientGroup.mk_surjective q
             exact ⟨QuotientGroup.mk g, rfl⟩⟩
      exact Nat.card_congr eQuot
    have : Finite (G0 ⧸ N) := Nat.finite_of_card_ne_zero (by rw [hcard_eq]; exact (@Nat.card_pos _ _ hfin).ne')
    let _ : Fintype (G0 ⧸ N) := Fintype.ofFinite _
    ext a
    rw [MonoidHom.mem_ker, hrecN, MonoidHom.mem_range]
    constructor
    · intro ha
      let k : ℤ := Multiplicative.toAdd (a : A0)
      have hm_pos : 0 < m := @Nat.card_pos _ _ hfin
      have hm_ne : (m : ℤ) ≠ 0 := by omega
      let r : ℕ := (k % (m : ℤ)).toNat
      have hr_lt : r < m := by
        have h0 := Int.emod_nonneg k hm_ne
        have h1 := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < m)
        omega
      have hr_zero : r = 0 := by
        by_contra hr_pos
        have hr_gt : 0 < r := Nat.pos_of_ne_zero hr_pos
        have hrm : QuotientGroup.mk' N (Multiplicative.ofAdd (r : ℤ_[3])) = 1 := by
          have hdecomp : k = (m : ℤ) * (k / (m : ℤ)) + (r : ℤ) := by
            dsimp only [r, k]
            rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm_ne)]
            linarith [Int.mul_ediv_add_emod (Multiplicative.toAdd (a : A0)) (m : ℤ)]
          have hpowm : QuotientGroup.mk' N (v0 ⟨Multiplicative.ofAdd (k / (m : ℤ)), fun _ _ => rfl⟩) ^ m = 1 := by
            rw [← hcard_eq, Nat.card_eq_fintype_card]
            exact pow_card_eq_one
          have hv_eq : v0 a =
              (v0 ⟨Multiplicative.ofAdd (k / (m : ℤ)), fun _ _ => rfl⟩) ^ m *
                Multiplicative.ofAdd (r : ℤ_[3]) := by
            simp only [v0, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
              ← ofAdd_nsmul, ← ofAdd_add, nsmul_eq_mul]
            congr 1
            norm_cast
          have hprod := congr_arg (QuotientGroup.mk' N) hv_eq
          rw [map_mul, map_pow, hpowm, one_mul, ha] at hprod
          exact hprod.symm
        let fFin : Fin r → G0 ⧸ N := fun j =>
          QuotientGroup.mk' N (Multiplicative.ofAdd ((j : ℕ) : ℤ_[3]))
        have hfFin_surj : Function.Surjective fFin := by
          intro q
          obtain ⟨⟨b, _⟩, rfl⟩ := hsurj q
          obtain ⟨g, hqg⟩ := QuotientGroup.mk_surjective (recN ⟨b, fun _ _ => rfl⟩)
          let x := Multiplicative.toAdd g
          let S : Set ℤ_[3] := {y : ℤ_[3] | Multiplicative.ofAdd (-x + y) ∈ N}
          have hSopen : IsOpen S := by
            have hN' : IsOpen {z : ℤ_[3] | Multiplicative.ofAdd z ∈ N} := hNopen
            exact hN'.preimage (continuous_const.add continuous_id)
          obtain ⟨n, hn⟩ := PadicInt.denseRange_natCast.exists_mem_open hSopen ⟨x, by simp [S, N.one_mem]⟩
          have hnq : QuotientGroup.mk' N (Multiplicative.ofAdd (n : ℤ_[3])) =
              recN ⟨b, fun _ _ => rfl⟩ := by
            rw [← hqg]
            change QuotientGroup.mk (Multiplicative.ofAdd (n : ℤ_[3])) = QuotientGroup.mk g
            rw [QuotientGroup.eq]
            change (Multiplicative.ofAdd (n : ℤ_[3]))⁻¹ * g ∈ N
            simpa [S, x] using N.inv_mem hn
          refine ⟨⟨n % r, Nat.mod_lt n hr_gt⟩, ?_⟩
          rw [← hnq]
          change QuotientGroup.mk' N (Multiplicative.ofAdd ((n % r : ℕ) : ℤ_[3])) =
            QuotientGroup.mk' N (Multiplicative.ofAdd (n : ℤ_[3]))
          have hdiv := Nat.div_add_mod n r
          have hsplit : Multiplicative.ofAdd (n : ℤ_[3]) =
              Multiplicative.ofAdd (r : ℤ_[3]) ^ (n / r) *
                Multiplicative.ofAdd ((n % r : ℕ) : ℤ_[3]) := by
            rw [← ofAdd_nsmul, ← ofAdd_add, nsmul_eq_mul]
            congr 1
            norm_cast
            rw [mul_comm]
            exact hdiv.symm
          rw [hsplit, map_mul, map_pow, hrm, one_pow, one_mul]
        have hle := Fintype.card_le_of_surjective fFin hfFin_surj
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard_eq] at hle
        omega
      have hdvd : (m : ℤ) ∣ k := by
        refine Int.dvd_of_emod_eq_zero ?_
        have h0 := Int.emod_nonneg k hm_ne
        have hto : ((r : ℕ) : ℤ) = 0 := congrArg Nat.cast hr_zero
        dsimp only [r] at hto
        omega
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨⟨Multiplicative.ofAdd q, fun _ _ => rfl⟩, Subtype.ext ?_⟩
      rw [normMap_triv]
      change Multiplicative.ofAdd (m * q) = (a : A0)
      rw [← hq, ofAdd_toAdd]
    · rintro ⟨b, rfl⟩
      change QuotientGroup.mk' N (v0 (normMap G0 A0 (le_top : N ≤ ⊤) hfin b)) = 1
      have hpow : v0 (normMap G0 A0 (le_top : N ≤ ⊤) hfin b) =
          (v0 ⟨(b : A0), fun _ _ => rfl⟩) ^ m := by
        rw [← map_pow]
        congr 1
        apply Subtype.ext
        rw [normMap_triv]
        rfl
      rw [hpow, map_pow, ← hcard_eq, Nat.card_eq_fintype_card, pow_card_eq_one]

def d' : G0 →* Multiplicative ℤ_[3] where
  toFun g := Multiplicative.ofAdd ((2 : ℤ_[3]) * Multiplicative.toAdd g)
  map_one' := by simp
  map_mul' x y := by simp [mul_add]

lemma d'_cont : Continuous d' := by
  change Continuous (fun x : ℤ_[3] => (2 : ℤ_[3]) * x)
  exact continuous_const.mul continuous_id

lemma d'_surj : Function.Surjective d' := by
  intro y
  have hu : IsUnit (2 : ℤ_[3]) := by
    rw [PadicInt.isUnit_iff]
    exact PadicInt.norm_intCast_eq_one_iff.mpr (by decide)
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨Multiplicative.ofAdd ((u⁻¹ : ℤ_[3]ˣ) * Multiplicative.toAdd y), ?_⟩
  change Multiplicative.ofAdd ((2 : ℤ_[3]) * ((u⁻¹ : ℤ_[3]ˣ) * Multiplicative.toAdd y)) = y
  rw [← mul_assoc, ← hu_eq]
  change Multiplicative.ofAdd (((u : ℤ_[3]) * (u⁻¹ : ℤ_[3]ˣ)) * Multiplicative.toAdd y) = y
  simp [ofAdd_toAdd]

theorem main : ¬ (type_of% @OMA.S_mo_221305.main) := by
  intro h
  have hhen := h 3 G0 open_normal_pGroup A0 open_stab classFieldAxiom_proof
    d0 continuous_id Function.surjective_id v0 henselian_v0 rho0 norm_res_rho0
    d' d'_cont d'_surj
  obtain ⟨a, ha⟩ := hhen.1 1
  have hle' : (commutator G0).topologicalClosure ≤ d'.ker :=
    (commutator G0).topologicalClosure_minimal
      (Subgroup.commutator_le.mpr fun _ _ _ _ => by
        rw [MonoidHom.mem_ker, map_commutatorElement]
        exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _))
      (isClosed_singleton.preimage d'_cont)
  have ha' : (2 : ℤ_[3]) * ((Multiplicative.toAdd (a : A0) : ℤ) : ℤ_[3]) = 1 := by
    have hcomp : ((QuotientGroup.lift (commutator G0).topologicalClosure d' hle').comp rho0) a =
        d' (v0 a) := by
      change QuotientGroup.lift (commutator G0).topologicalClosure d' hle'
        (QuotientGroup.mk' (commutator G0).topologicalClosure (v0 a)) = d' (v0 a)
      exact QuotientGroup.lift_mk' _ _ (v0 a)
    rw [hcomp] at ha
    exact Multiplicative.ofAdd.injective ha
  have hZ : ((2 * Multiplicative.toAdd (a : A0) : ℤ) : ℤ_[3]) = ((1 : ℤ) : ℤ_[3]) := by
    push_cast
    exact ha'
  have heq : 2 * Multiplicative.toAdd (a : A0) = 1 := Int.cast_injective hZ
  omega

end
end OMA_mo_221305_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_221305.main) :=
  OMA_mo_221305_Proof.main
