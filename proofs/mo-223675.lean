import OMAStatements.S_mo_223675
import Mathlib

namespace OMA.Proof_mo_223675

private abbrev M2 := Matrix (Fin 2) (Fin 2) (ZMod 3)
private abbrev G := Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)

private def tMat : M2 := !![2, 0; 0, 2]

private def t : G :=
  Units.mkOfMulEqOne tMat tMat (by ext i j; fin_cases i <;> fin_cases j <;> decide)

private lemma t_sq : t ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma t_ne_one : t ≠ 1 := by
  intro h
  have h00 := congr_arg (fun g : G => (g : M2) 0 0) h
  revert h00
  decide

private lemma orderOf_t : orderOf t = 2 := by
  exact orderOf_eq_prime t_sq t_ne_one

private lemma t_central (g : G) : t * g = g * t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [t, tMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma centralizer_t_eq_top : Subgroup.centralizer ({t} : Set G) = ⊤ := by
  ext g
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, Subgroup.mem_top, iff_true]
  rintro _ rfl
  exact t_central g

private def lineVec : Fin 4 → (Fin 2 → ZMod 3)
  | ⟨0, _⟩ => ![1, 0]
  | ⟨1, _⟩ => ![0, 1]
  | ⟨2, _⟩ => ![1, 1]
  | ⟨3, _⟩ => ![1, 2]

private def normLine (v : Fin 2 → ZMod 3) : Fin 4 :=
  if v 0 = 0 then ⟨1, by decide⟩
  else if v 1 = 0 then ⟨0, by decide⟩
  else if v 0 = v 1 then ⟨2, by decide⟩
  else ⟨3, by decide⟩

private lemma normLine_smul (c : ZMod 3) (hc : c ≠ 0) (v : Fin 2 → ZMod 3) :
    normLine (c • v) = normLine v := by
  have h1 : ∀ a b c : ZMod 3, c ≠ 0 →
      normLine ![c * a, c * b] = normLine ![a, b] := by
    decide
  have hv : v = ![v 0, v 1] := by
    ext i; fin_cases i <;> rfl
  have hcv : c • v = ![c * v 0, c * v 1] := by
    ext i; fin_cases i <;> simp [Pi.smul_apply]
  rw [hcv, h1 (v 0) (v 1) c hc, ← hv]

private lemma lineVec_normLine (v : Fin 2 → ZMod 3) (hv : v ≠ 0) :
    ∃ c : ZMod 3, c ≠ 0 ∧ v = c • lineVec (normLine v) := by
  have hcheck : ∀ a b : ZMod 3, (a ≠ 0 ∨ b ≠ 0) →
      ∃ c : ZMod 3, c ≠ 0 ∧ (![a, b] : Fin 2 → ZMod 3) = c • lineVec (normLine ![a, b]) := by
    decide
  have hv' : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i; fin_cases i <;> simp [h]
  obtain ⟨c, hc, hce⟩ := hcheck (v 0) (v 1) hne
  refine ⟨c, hc, ?_⟩
  conv_lhs => rw [hv']
  conv_rhs => rw [hv']
  exact hce

private lemma mulVec_ne_zero (g : G) (v : Fin 2 → ZMod 3) (hv : v ≠ 0) :
    (g : M2).mulVec v ≠ 0 := by
  intro h0
  apply hv
  have h1 : ((g⁻¹ : G) : M2).mulVec ((g : M2).mulVec v) = 0 := by rw [h0, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec] at h1
  have hmul : ((g⁻¹ : G) : M2) * (g : M2) = 1 := by
    simpa using congr_arg Units.val (inv_mul_cancel g)
  rw [hmul, Matrix.one_mulVec] at h1
  exact h1

private def actFun (g : G) (i : Fin 4) : Fin 4 :=
  normLine ((g : M2).mulVec (lineVec i))

private lemma actFun_one (i : Fin 4) : actFun 1 i = i := by
  fin_cases i <;> decide

private lemma actFun_mul (g h : G) (i : Fin 4) : actFun (g * h) i = actFun g (actFun h i) := by
  unfold actFun
  have hvne : lineVec i ≠ 0 := by fin_cases i <;> decide
  have hhv : (h : M2).mulVec (lineVec i) ≠ 0 := mulVec_ne_zero h _ hvne
  obtain ⟨c, hc, hce⟩ := lineVec_normLine _ hhv
  have hmul : ((g * h : G) : M2).mulVec (lineVec i) =
      c • ((g : M2).mulVec (lineVec (normLine ((h : M2).mulVec (lineVec i))))) := by
    change ((g : M2) * (h : M2)).mulVec (lineVec i) = _
    rw [← Matrix.mulVec_mulVec]
    conv_lhs => rw [hce]
    rw [Matrix.mulVec_smul]
  rw [hmul, normLine_smul c hc]

private def actHom : G →* Equiv.Perm (Fin 4) where
  toFun g :=
    { toFun := actFun g
      invFun := actFun g⁻¹
      left_inv := fun i => by rw [← actFun_mul, inv_mul_cancel, actFun_one]
      right_inv := fun i => by rw [← actFun_mul, mul_inv_cancel, actFun_one] }
  map_one' := Equiv.ext fun i => actFun_one i
  map_mul' g h := Equiv.ext fun i => actFun_mul g h i

private lemma ker_actHom : actHom.ker = Subgroup.zpowers t := by
  have hscalar : ∀ A : M2,
      (∀ i : Fin 4, normLine (A.mulVec (lineVec i)) = i) →
      A 0 0 ≠ 0 → A = !![1, 0; 0, 1] ∨ A = tMat := by
    intro A hA h00
    have h0 := hA 0
    have h1 := hA 1
    have h2 := hA 2
    have hcheck : ∀ a b c d : ZMod 3,
        a ≠ 0 →
        normLine ((!![a, b; c, d] : M2).mulVec (lineVec 0)) = 0 →
        normLine ((!![a, b; c, d] : M2).mulVec (lineVec 1)) = 1 →
        normLine ((!![a, b; c, d] : M2).mulVec (lineVec 2)) = 2 →
        (!![a, b; c, d] : M2) = !![1, 0; 0, 1] ∨ (!![a, b; c, d] : M2) = tMat := by
      decide
    have hAeq : A = !![A 0 0, A 0 1; A 1 0, A 1 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hAeq] at h0 h1 h2 ⊢
    exact hcheck (A 0 0) (A 0 1) (A 1 0) (A 1 1) h00 h0 h1 h2
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    have hfix : ∀ i : Fin 4, normLine ((g : M2).mulVec (lineVec i)) = i := by
      intro i
      exact congr_arg (fun σ : Equiv.Perm (Fin 4) => σ i) hg
    have h00 : (g : M2) 0 0 ≠ 0 := by
      have h0 := hfix 0
      intro hzero
      have hv : (g : M2).mulVec (lineVec 0) 0 = 0 := by
        simp [lineVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hzero]
      have h1 : normLine ((g : M2).mulVec (lineVec 0)) = ⟨1, by decide⟩ := by
        simp [normLine, hv]
      rw [h0] at h1
      revert h1; decide
    rcases hscalar (g : M2) hfix h00 with h1 | ht
    · have hg1 : g = 1 := by
        ext i j; rw [h1]; fin_cases i <;> fin_cases j <;> rfl
      rw [hg1]; exact one_mem _
    · have hgt : g = t := by
        ext i j; rw [ht]; rfl
      rw [hgt]; exact Subgroup.mem_zpowers t
  · intro hg
    rw [Subgroup.mem_zpowers_iff] at hg
    obtain ⟨k, rfl⟩ := hg
    rw [map_zpow]
    have ht1 : actHom t = 1 := by
      ext i; fin_cases i <;> decide
    rw [ht1, one_zpow]

private lemma card_G_eq : Nat.card G = 48 := by
  have h1 : Fintype.card G = 48 := by
    let allMats : Finset M2 := Finset.univ.filter (fun A : M2 => A.det ≠ 0)
    have hcard_mats : allMats.card = 48 := by decide
    have hbij : Fintype.card G = allMats.card := by
      refine Fintype.card_of_bijective (f := fun g : G => (⟨(g : M2), by
        simp only [allMats, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hdet0
        have hmul : ((g : M2) * ((g⁻¹ : G) : M2)).det = 1 := by
          have h1 : (g : M2) * ((g⁻¹ : G) : M2) = 1 := by
            simpa using congr_arg Units.val (mul_inv_cancel g)
          rw [h1, Matrix.det_one]
        rw [Matrix.det_mul, hdet0, zero_mul] at hmul
        exact zero_ne_one hmul⟩ : {A : M2 // A ∈ allMats})) ?_
      constructor
      · intro a b hab
        exact Units.ext (congr_arg Subtype.val hab)
      · rintro ⟨A, hA⟩
        have hdet : A.det ≠ 0 := (Finset.mem_filter.mp hA).2
        have hdetu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
        refine ⟨Units.mkOfMulEqOne A A⁻¹ (Matrix.mul_nonsing_inv A hdetu), Subtype.ext rfl⟩
    rw [hbij, hcard_mats]
  rw [Nat.card_eq_fintype_card, h1]

private lemma actHom_surjective : Function.Surjective actHom := by
  have hcard_range : Nat.card actHom.range = 24 := by
    have h1 := Subgroup.card_mul_index actHom.ker
    have hker_card : Nat.card actHom.ker = 2 := by
      rw [ker_actHom, Nat.card_zpowers, orderOf_t]
    have hind : actHom.ker.index = Nat.card actHom.range := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange actHom).toEquiv]
      rfl
    rw [hker_card, hind, card_G_eq] at h1
    omega
  have htop : actHom.range = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [hcard_range, Nat.card_eq_fintype_card]
    decide
  intro σ
  have hmem : σ ∈ actHom.range := htop ▸ Subgroup.mem_top σ
  exact hmem

private def genA : G :=
  Units.mkOfMulEqOne !![1, 1; 0, 1] !![1, 2; 0, 1] (by ext i j; fin_cases i <;> fin_cases j <;> decide)

private def genB : G :=
  Units.mkOfMulEqOne !![1, 0; 0, 2] !![1, 0; 0, 2] (by ext i j; fin_cases i <;> fin_cases j <;> decide)

private def s3ToG (σ : Equiv.Perm (Fin 3)) : G :=
  if σ = 1 then 1
  else if σ = Equiv.swap 0 1 * Equiv.swap 1 2 then genA
  else if σ = Equiv.swap 1 2 * Equiv.swap 0 1 then genA ^ 2
  else if σ = Equiv.swap 0 1 then genB
  else if σ = Equiv.swap 0 2 then genA * genB
  else genA ^ 2 * genB

private lemma s3ToG_hom : ∀ σ τ : Equiv.Perm (Fin 3), s3ToG (σ * τ) = s3ToG σ * s3ToG τ := by
  decide

private lemma s3ToG_inj : Function.Injective s3ToG := by
  decide

private lemma exists_S3_subgroup :
    ∃ H : Subgroup G, H ≤ Subgroup.centralizer ({t} : Set G) ∧ Nonempty (H ≃* Equiv.Perm (Fin 3)) := by
  let f : Equiv.Perm (Fin 3) →* G :=
    { toFun := s3ToG
      map_one' := by decide
      map_mul' := s3ToG_hom }
  refine ⟨f.range, by rw [centralizer_t_eq_top]; exact le_top, ?_⟩
  exact ⟨(MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => s3ToG_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩).symm⟩

private lemma sl2_unique_involution (g : G) (hdet : (g : M2).det = 1) (hsq : g ^ 2 = 1) (hne : g ≠ 1) :
    g = t := by
  have hcheck : ∀ a b c d : ZMod 3,
      (!![a, b; c, d] : M2).det = 1 →
      (!![a, b; c, d] : M2) * (!![a, b; c, d] : M2) = 1 →
      (!![a, b; c, d] : M2) ≠ 1 →
      (!![a, b; c, d] : M2) = tMat := by
    decide
  have hg : (g : M2) = !![(g : M2) 0 0, (g : M2) 0 1; (g : M2) 1 0, (g : M2) 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hmul : (g : M2) * (g : M2) = 1 := by
    have := congr_arg (fun u : G => (u : M2)) hsq
    simpa [sq] using this
  have hneM : (g : M2) ≠ 1 := fun h => hne (Units.ext h)
  rw [hg] at hdet hmul hneM
  have hres := hcheck ((g : M2) 0 0) ((g : M2) 0 1) ((g : M2) 1 0) ((g : M2) 1 1) hdet hmul hneM
  exact Units.ext (hg.trans hres)

private lemma main_proof :
    ¬ ∀ n : ℕ, 3 ≤ n → ∀ (G' : Type) [Group G'] [Finite G'] (t' : G'), orderOf t' = 2 →
      (∃ φ : Subgroup.centralizer {t'} →* Equiv.Perm (Fin (n - 2)), Function.Surjective φ ∧
        φ.ker = (Subgroup.zpowers t').subgroupOf (Subgroup.centralizer {t'})) →
      (∃ H : Subgroup G', H ≤ Subgroup.centralizer {t'} ∧ Nonempty (H ≃* Equiv.Perm (Fin (n - 3)))) →
      ∃ L : Subgroup G', L ≤ Subgroup.centralizer {t'} ∧ L ⊓ Subgroup.zpowers t' = ⊥ ∧
        L ⊔ Subgroup.zpowers t' = Subgroup.centralizer {t'} := by
  intro hall
  have hφ : ∃ φ : Subgroup.centralizer ({t} : Set G) →* Equiv.Perm (Fin 4), Function.Surjective φ ∧
      φ.ker = (Subgroup.zpowers t).subgroupOf (Subgroup.centralizer ({t} : Set G)) := by
    let φ : Subgroup.centralizer ({t} : Set G) →* Equiv.Perm (Fin 4) :=
      actHom.comp (Subgroup.centralizer ({t} : Set G)).subtype
    refine ⟨φ, ?_, ?_⟩
    · intro σ
      obtain ⟨g, rfl⟩ := actHom_surjective σ
      exact ⟨⟨g, centralizer_t_eq_top ▸ Subgroup.mem_top g⟩, rfl⟩
    · ext ⟨g, hg⟩
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, φ, MonoidHom.comp_apply,
        Subgroup.coe_subtype]
      have := SetLike.ext_iff.mp ker_actHom g
      simpa [MonoidHom.mem_ker] using this
  obtain ⟨L, _, hinf, hsup⟩ := hall 6 (by omega) G t orderOf_t hφ exists_S3_subgroup
  rw [centralizer_t_eq_top] at hsup
  have hcard_L : Nat.card L = 24 := by
    let ψ : L →* Equiv.Perm (Fin 4) := actHom.comp L.subtype
    have hψ_inj : Function.Injective ψ := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      rintro ⟨x, hxL⟩ hxker
      have hx_act : x ∈ actHom.ker := hxker
      rw [ker_actHom] at hx_act
      have hxbot : x ∈ (⊥ : Subgroup G) := hinf ▸ ⟨hxL, hx_act⟩
      exact Subtype.ext (Subgroup.mem_bot.mp hxbot)
    have hψ_surj : Function.Surjective ψ := by
      intro σ
      obtain ⟨g, rfl⟩ := actHom_surjective σ
      have hg : g ∈ L ⊔ Subgroup.zpowers t := hsup ▸ Subgroup.mem_top g
      have hcomm : ∀ l ∈ L, ∀ z ∈ Subgroup.zpowers t, l * z = z * l := by
        intro l _ z hz
        rw [Subgroup.mem_zpowers_iff] at hz
        obtain ⟨k, rfl⟩ := hz
        have htc : Commute l t := (t_central l).symm
        exact htc.zpow_right k
      have hmem_mul : ∃ l ∈ L, ∃ z ∈ Subgroup.zpowers t, l * z = g := by
        let K : Subgroup G :=
          { carrier := {y : G | ∃ l ∈ L, ∃ z ∈ Subgroup.zpowers t, l * z = y}
            one_mem' := ⟨1, one_mem _, 1, one_mem _, one_mul 1⟩
            mul_mem' := by
              rintro _ _ ⟨l1, hl1, z1, hz1, rfl⟩ ⟨l2, hl2, z2, hz2, rfl⟩
              refine ⟨l1 * l2, L.mul_mem hl1 hl2, z1 * z2, (Subgroup.zpowers t).mul_mem hz1 hz2, ?_⟩
              calc (l1 * l2) * (z1 * z2) = l1 * (l2 * z1) * z2 := by group
                _ = l1 * (z1 * l2) * z2 := by rw [hcomm l2 hl2 z1 hz1]
                _ = (l1 * z1) * (l2 * z2) := by group
            inv_mem' := by
              rintro _ ⟨l, hl, z, hz, rfl⟩
              refine ⟨l⁻¹, L.inv_mem hl, z⁻¹, (Subgroup.zpowers t).inv_mem hz, ?_⟩
              rw [mul_inv_rev, hcomm l⁻¹ (L.inv_mem hl) z⁻¹ ((Subgroup.zpowers t).inv_mem hz)] }
        have hleK : L ⊔ Subgroup.zpowers t ≤ K :=
          sup_le (fun l hl => ⟨l, hl, 1, one_mem _, mul_one l⟩)
                 (fun z hz => ⟨1, one_mem _, z, hz, one_mul z⟩)
        exact hleK hg
      obtain ⟨l, hl, z, hz, rfl⟩ := hmem_mul
      refine ⟨⟨l, hl⟩, ?_⟩
      have hz1 : actHom z = 1 := (MonoidHom.mem_ker.mp (ker_actHom.symm ▸ hz))
      simp [ψ, map_mul, hz1]
    have hcard_eq := Nat.card_congr (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)
    rw [hcard_eq, Nat.card_eq_fintype_card]
    decide
  let detHom : L →* (ZMod 3)ˣ := (Matrix.GeneralLinearGroup.det).comp L.subtype
  have hker_card : 2 ∣ Nat.card detHom.ker := by
    have hlag := Subgroup.card_mul_index detHom.ker
    have hind_le : detHom.ker.index ≤ 2 := by
      have hind_eq : detHom.ker.index = Nat.card detHom.range := by
        rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange detHom).toEquiv]
        rfl
      rw [hind_eq]
      have hsub : Nat.card detHom.range ≤ Nat.card (ZMod 3)ˣ := Subgroup.card_le_card_group _
      have hcard_u : Nat.card (ZMod 3)ˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
      omega
    rw [hcard_L] at hlag
    have : detHom.ker.index = 1 ∨ detHom.ker.index = 2 := by
      have hne0 : detHom.ker.index ≠ 0 := by intro h0; rw [h0, mul_zero] at hlag; omega
      omega
    rcases this with h1 | h2
    · rw [h1, mul_one] at hlag; exact ⟨12, by omega⟩
    · rw [h2] at hlag; exact ⟨6, by omega⟩
  haveI : Fintype detHom.ker := Fintype.ofFinite _
  have hker_card' : 2 ∣ Fintype.card detHom.ker := by
    rwa [← Nat.card_eq_fintype_card]
  obtain ⟨⟨⟨x, hxL⟩, hxker⟩, hord⟩ := exists_prime_orderOf_dvd_card 2 hker_card'
  have hx_det : (x : M2).det = 1 := by
    have hmem : detHom ⟨x, hxL⟩ = 1 := hxker
    have := congr_arg Units.val hmem
    simpa [detHom] using this
  have hx_sq : x ^ 2 = 1 := by
    let u : detHom.ker := ⟨⟨x, hxL⟩, hxker⟩
    have hpow : u ^ 2 = 1 := by
      have h1 : u ^ orderOf u = 1 := pow_orderOf_eq_one u
      have hu : orderOf u = 2 := hord
      rw [hu] at h1
      exact h1
    have := congr_arg (fun v : detHom.ker => v.1.1) hpow
    simpa [u] using this
  have hx_ne : x ≠ 1 := by
    intro h1
    have h1' : (⟨⟨x, hxL⟩, hxker⟩ : detHom.ker) = 1 := Subtype.ext (Subtype.ext h1)
    rw [h1', orderOf_one] at hord
    omega
  have hxt : x = t := sl2_unique_involution x hx_det hx_sq hx_ne
  have htL : t ∈ L := hxt ▸ hxL
  have htbot : t ∈ (⊥ : Subgroup G) := hinf ▸ ⟨htL, Subgroup.mem_zpowers t⟩
  exact t_ne_one (Subgroup.mem_bot.mp htbot)

end OMA.Proof_mo_223675

theorem OMA.solution : type_of% @OMA.S_mo_223675.main :=
  OMA.Proof_mo_223675.main_proof
