import OMAStatements.S_mo_416995

namespace OMA.S_mo_416995_proof

open scoped Pointwise

private def FrobeniusCond (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ (H : Subgroup G), IsPGroup p H → H ≠ ⊥ →
    IsPGroup p (Subgroup.normalizer (H : Set G) ⧸
      (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G)))

private lemma card_lt_card_of_lt {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (h : A < B) : Nat.card A < Nat.card B := by
  refine lt_of_le_of_ne (Subgroup.card_le_of_le h.le) fun heq => ?_
  exact h.ne (Subgroup.eq_of_le_of_card_ge h.le heq.ge)

private lemma card_subgroup_lt_of_ne_top {G : Type*} [Group G] [Finite G] {M : Subgroup G}
    (hM : M ≠ ⊤) : Nat.card M < Nat.card G := by
  rw [← M.index_mul_card]
  exact lt_mul_of_one_lt_left Nat.card_pos (Subgroup.one_lt_index_of_ne_top hM)

private lemma card_quotient_lt_of_ne_bot {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    (hN : N ≠ ⊥) : Nat.card (G ⧸ N) < Nat.card G := by
  rw [← Subgroup.index_eq_card, ← N.index_mul_card]
  exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (N.one_lt_card_iff_ne_bot.mpr hN)

private lemma eq_one_of_isPGroup_of_not_dvd_orderOf {Q : Type*} [Group Q] {p : ℕ}
    [Fact p.Prime] (hQ : IsPGroup p Q) {x : Q} (hx : ¬ p ∣ orderOf x) : x = 1 := by
  obtain ⟨k, hk⟩ := hQ.exists_orderOf_eq_pow x
  cases k with
  | zero =>
    rw [pow_zero] at hk
    exact orderOf_eq_one_iff.mp hk
  | succ k =>
    exfalso
    exact hx (hk ▸ dvd_pow_self p (Nat.succ_ne_zero k))

private lemma isPGroup_of_forall_not_dvd_orderOf_eq_one {Q : Type*} [Group Q] [Finite Q]
    {p : ℕ} [hp : Fact p.Prime]
    (h : ∀ x : Q, ¬ p ∣ orderOf x → x = 1) : IsPGroup p Q := by
  rw [IsPGroup.iff_orderOf]
  intro g
  obtain ⟨e, m, hm, hord⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p hp.out.ne_one
  have hgx : orderOf (g ^ p ^ e) = m := by
    rw [orderOf_pow, hord, Nat.gcd_eq_right (dvd_mul_right (p ^ e) m),
      Nat.mul_div_cancel_left m (pow_pos hp.out.pos e)]
  have hm1 : m = 1 := by
    rw [← hgx, orderOf_eq_one_iff]
    exact h (g ^ p ^ e) (hgx.symm ▸ hm)
  exact ⟨e, by rw [hord, hm1, mul_one]⟩

private lemma exists_lift_not_dvd_orderOf {G Q : Type*} [Group G] [Finite G] [Group Q]
    {p : ℕ} [hp : Fact p.Prime] (f : G →* Q) (hf : Function.Surjective f)
    {y : Q} (hy : ¬ p ∣ orderOf y) :
    ∃ x : G, f x = y ∧ ¬ p ∣ orderOf x := by
  obtain ⟨z, rfl⟩ := hf y
  obtain ⟨e, m, hm, hord⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos z).ne' p hp.out.ne_one
  have hcop : (p ^ e).Coprime (orderOf (f z)) := (hp.out.coprime_pow_of_not_dvd hy).symm
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨(z ^ p ^ e) ^ k, ?_, ?_⟩
  · rw [map_pow, map_pow, hk]
  · have hze : orderOf (z ^ p ^ e) = m := by
      rw [orderOf_pow, hord, Nat.gcd_eq_right (dvd_mul_right (p ^ e) m),
        Nat.mul_div_cancel_left m (pow_pos hp.out.pos e)]
    intro hdiv
    exact hm (hdiv.trans ((orderOf_pow_dvd k).trans hze.dvd))

private lemma mem_smul_sylow_iff {G : Type*} [Group G] {p : ℕ} {P : Sylow p G} {g x : G} :
    x ∈ ((g • P : Sylow p G) : Subgroup G) ↔ g⁻¹ * x * g ∈ (P : Subgroup G) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    MulAut.smul_def, MulAut.conj_apply, inv_inv]

private lemma isComplement'_sylow_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] {K : Subgroup G} [K.Normal]
    (hK_ndvd : ¬ p ∣ Nat.card K) (hQ : IsPGroup p (G ⧸ K)) (P : Sylow p G) :
    Subgroup.IsComplement' K (P : Subgroup G) := by
  obtain ⟨k, hk⟩ := hQ.exists_card_eq
  have hKidx : K.index = p ^ k := by rwa [Subgroup.index_eq_card]
  obtain ⟨m, hm⟩ := P.isPGroup'.exists_card_eq
  have h1 : p ^ k ∣ Nat.card (P : Subgroup G) :=
    P.pow_dvd_card_of_pow_dvd_card (hKidx ▸ K.index_dvd_card)
  have h2 : Nat.card (P : Subgroup G) ∣ p ^ k := by
    have hP_dvd : p ^ m ∣ Nat.card K * p ^ k := by
      rw [← hm, ← hKidx, K.card_mul_index]
      exact (P : Subgroup G).card_subgroup_dvd_card
    have hcop : (p ^ m).Coprime (Nat.card K) := (hp.out.coprime_pow_of_not_dvd hK_ndvd).symm
    rw [hm]
    exact hcop.dvd_of_dvd_mul_left hP_dvd
  have hcardP : Nat.card (P : Subgroup G) = K.index := by
    rw [hKidx]
    exact Nat.dvd_antisymm h2 h1
  refine Subgroup.isComplement'_of_coprime ?_ ?_
  · rw [hcardP, K.card_mul_index]
  · rw [hm]
    exact hp.out.coprime_pow_of_not_dvd hK_ndvd

private lemma not_dvd_card_and_isPGroup_of_isComplement' {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {K : Subgroup G} [K.Normal] {P : Sylow p G}
    (hKP : Subgroup.IsComplement' K (P : Subgroup G)) :
    ¬ p ∣ Nat.card K ∧ IsPGroup p (G ⧸ K) := by
  refine ⟨?_, ?_⟩
  · rw [← hKP.index_eq_card]
    exact P.not_dvd_index
  · exact P.isPGroup'.of_equiv hKP.symm.QuotientMulEquiv.symm

private lemma mem_of_not_dvd_orderOf_of_isPGroup_quotient {G : Type*} [Group G] {p : ℕ}
    [Fact p.Prime] {K : Subgroup G} [K.Normal] (hQ : IsPGroup p (G ⧸ K))
    {g : G} (hg : ¬ p ∣ orderOf g) : g ∈ K := by
  rw [← QuotientGroup.eq_one_iff]
  apply eq_one_of_isPGroup_of_not_dvd_orderOf hQ
  intro hdvd
  exact hg (hdvd.trans (orderOf_map_dvd (QuotientGroup.mk' K) g))

private lemma exists_normal_complement_of_normal_subgroup {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {M : Subgroup G} [hM : M.Normal]
    (hGM : IsPGroup p (G ⧸ M))
    {K₀ : Subgroup M} [K₀.Normal]
    (hK₀_ndvd : ¬ p ∣ Nat.card K₀) (hK₀_quot : IsPGroup p (M ⧸ K₀))
    (P : Sylow p G) :
    ∃ K : Subgroup G, K.Normal ∧ Subgroup.IsComplement' K (P : Subgroup G) := by
  let K : Subgroup G := K₀.map M.subtype
  have hK_norm : K.Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨m, hmK, rfl⟩ := Subgroup.mem_map.mp hx
    have hgm : g * (m : G) * g⁻¹ ∈ M := hM.conj_mem (m : G) m.2 g
    refine Subgroup.mem_map.mpr ⟨⟨g * (m : G) * g⁻¹, hgm⟩, ?_, rfl⟩
    apply mem_of_not_dvd_orderOf_of_isPGroup_quotient hK₀_quot
    have hord : orderOf (⟨g * (m : G) * g⁻¹, hgm⟩ : M) = orderOf m := by
      rw [Subgroup.orderOf_mk, ← Subgroup.orderOf_coe m]
      simpa [MulAut.conj_apply] using MulEquiv.orderOf_eq (MulAut.conj g) (m : G)
    rw [hord]
    intro hdvd
    exact hK₀_ndvd (hdvd.trans (K₀.orderOf_dvd_natCard hmK))
  haveI : K.Normal := hK_norm
  have hK_ndvd : ¬ p ∣ Nat.card K := by
    dsimp only [K]
    rwa [Subgroup.card_subtype M K₀]
  have hK_quot : IsPGroup p (G ⧸ K) := by
    obtain ⟨a, ha⟩ := hK₀_quot.exists_card_eq
    obtain ⟨b, hb⟩ := hGM.exists_card_eq
    apply IsPGroup.of_card (n := a + b)
    rw [← Subgroup.index_eq_card]
    dsimp only [K]
    rw [Subgroup.index_map_subtype K₀, Subgroup.index_eq_card, Subgroup.index_eq_card, ha, hb,
      pow_add]
  exact ⟨K, hK_norm, isComplement'_sylow_of_normal hK_ndvd hK_quot P⟩

private lemma frobeniusCond_subgroup {G : Type*} [Group G] {p : ℕ}
    (hF : FrobeniusCond p G) (M : Subgroup G) : FrobeniusCond p M := by
  intro H hH_p hH_ne
  let K : Subgroup G := H.map M.subtype
  have hK_p : IsPGroup p K := hH_p.map M.subtype
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    apply hH_ne
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hmem : (x : G) ∈ K := Subgroup.mem_map_of_mem M.subtype hx
    rw [hbot, Subgroup.mem_bot] at hmem
    exact Subtype.ext hmem
  have hK := hF K hK_p hK_ne
  let ι : Subgroup.normalizer (H : Set M) →* Subgroup.normalizer (K : Set G) :=
    { toFun := fun m =>
        ⟨(m.1 : G), Subgroup.le_normalizer_map M.subtype (Subgroup.mem_map_of_mem M.subtype m.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let φ : Subgroup.normalizer (H : Set M) →*
      Subgroup.normalizer (K : Set G) ⧸
        (Subgroup.centralizer (K : Set G)).subgroupOf (Subgroup.normalizer (K : Set G)) :=
    (QuotientGroup.mk' _).comp ι
  have hker : (Subgroup.centralizer (H : Set M)).subgroupOf (Subgroup.normalizer (H : Set M)) =
      φ.ker := by
    ext m
    simp only [φ, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff, MonoidHom.mem_ker,
      MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, ι,
      MonoidHom.coe_mk, OneHom.coe_mk, K, SetLike.mem_coe, Subgroup.mem_map,
      Subgroup.subtype_apply]
    constructor
    · intro hm k hk
      obtain ⟨h, hh, rfl⟩ := hk
      exact congrArg Subtype.val (hm h hh)
    · intro hm h hh
      exact Subtype.ext (hm (h : G) ⟨h, hh, rfl⟩)
  have hinj : Function.Injective (QuotientGroup.lift _ φ hker.le) :=
    (QuotientGroup.injective_lift_iff _ φ hker.le).mpr hker
  exact hK.of_injective _ hinj

private lemma isPGroup_quotient_centralizer_of_normal {G : Type*} [Group G] {p : ℕ}
    (hF : FrobeniusCond p G) {N : Subgroup G} [N.Normal] (hN_p : IsPGroup p N) (hN_ne : N ≠ ⊥) :
    IsPGroup p (G ⧸ Subgroup.centralizer (N : Set G)) := by
  have hN := hF N hN_p hN_ne
  let ι : G →* Subgroup.normalizer (N : Set G) :=
    { toFun := fun g => ⟨g, by rw [Subgroup.normalizer_eq_top N]; trivial⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let φ : G →* Subgroup.normalizer (N : Set G) ⧸
      (Subgroup.centralizer (N : Set G)).subgroupOf (Subgroup.normalizer (N : Set G)) :=
    (QuotientGroup.mk' _).comp ι
  have hker : Subgroup.centralizer (N : Set G) = φ.ker := by
    ext g
    simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, ι, MonoidHom.coe_mk, OneHom.coe_mk]
  have hinj : Function.Injective (QuotientGroup.lift _ φ hker.le) :=
    (QuotientGroup.injective_lift_iff _ φ hker.le).mpr hker
  exact hN.of_injective _ hinj

private lemma frobeniusCond_quotient {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hF : FrobeniusCond p G) {N : Subgroup G} [N.Normal] (hN_p : IsPGroup p N) (hN_ne : N ≠ ⊥) :
    FrobeniusCond p (G ⧸ N) := by
  intro Hbar hHbar_p _
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective N
  let H : Subgroup G := Hbar.comap π
  have hH_p : IsPGroup p H := by
    apply hHbar_p.comap_of_ker_isPGroup π
    dsimp only [π]
    rwa [QuotientGroup.ker_mk']
  have hH_ne : H ≠ ⊥ := by
    intro hbot
    apply hN_ne
    exact le_bot_iff.mp (hbot ▸ QuotientGroup.le_comap_mk' N Hbar)
  have hH_quot := hF H hH_p hH_ne
  apply isPGroup_of_forall_not_dvd_orderOf_eq_one
  intro q hq
  obtain ⟨y, hy_eq, hy_ord⟩ := exists_lift_not_dvd_orderOf
    (QuotientGroup.mk' ((Subgroup.centralizer (Hbar : Set (G ⧸ N))).subgroupOf
      (Subgroup.normalizer (Hbar : Set (G ⧸ N)))))
    (QuotientGroup.mk'_surjective _) hq
  have hy1_ord : ¬ p ∣ orderOf (y : G ⧸ N) := by
    rwa [Subgroup.orderOf_coe]
  obtain ⟨x, hx_eq, hx_ord⟩ := exists_lift_not_dvd_orderOf π hπ_surj hy1_ord
  have hx_norm : x ∈ Subgroup.normalizer (H : Set G) := by
    dsimp only [H]
    rw [← Subgroup.comap_normalizer_eq_of_surjective Hbar hπ_surj, Subgroup.mem_comap, hx_eq]
    exact y.2
  have hx'_mem : (⟨x, hx_norm⟩ : Subgroup.normalizer (H : Set G)) ∈
      (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G)) := by
    apply mem_of_not_dvd_orderOf_of_isPGroup_quotient hH_quot
    rwa [Subgroup.orderOf_mk]
  have hx_cent : x ∈ Subgroup.centralizer (H : Set G) := hx'_mem
  have hy_cent : (y : G ⧸ N) ∈ Subgroup.centralizer (Hbar : Set (G ⧸ N)) := by
    rw [Subgroup.mem_centralizer_iff]
    intro hbar hhbar
    obtain ⟨h, rfl⟩ := hπ_surj hbar
    have hh : h ∈ H := hhbar
    rw [← hx_eq, ← map_mul, ← map_mul, hx_cent h hh]
  rw [← hy_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hy_cent

private lemma exists_normal_complement_of_central_p_subgroup {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {N : Subgroup G} [N.Normal]
    (hN_p : IsPGroup p N) (hN_cent : Subgroup.centralizer (N : Set G) = ⊤)
    {Kbar : Subgroup (G ⧸ N)} [Kbar.Normal]
    (hKbar_ndvd : ¬ p ∣ Nat.card Kbar) (hKbar_quot : IsPGroup p ((G ⧸ N) ⧸ Kbar))
    (P : Sylow p G) :
    ∃ L : Subgroup G, L.Normal ∧ Subgroup.IsComplement' L (P : Subgroup G) := by
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective N
  let K : Subgroup G := Kbar.comap π
  have hNK : N ≤ K := QuotientGroup.le_comap_mk' N Kbar
  have hGK_p : IsPGroup p (G ⧸ K) := by
    obtain ⟨k, hk⟩ := hKbar_quot.exists_card_eq
    apply IsPGroup.of_card (n := k)
    rw [← Subgroup.index_eq_card]
    dsimp only [K]
    rw [Subgroup.index_comap_of_surjective Kbar hπ_surj, Subgroup.index_eq_card, hk]
  let NK : Subgroup K := N.subgroupOf K
  have hNK_p : IsPGroup p NK := hN_p.of_equiv (Subgroup.subgroupOfEquivOfLe hNK).symm
  let ψ : K →* Kbar := π.subgroupComap Kbar
  have hψ_surj : Function.Surjective ψ :=
    MonoidHom.subgroupComap_surjective_of_surjective π Kbar hπ_surj
  have hψ_ker : NK = ψ.ker := by
    ext x
    dsimp only [NK]
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one]
    exact (QuotientGroup.eq_one_iff (x : G)).symm
  have hNK_idx : NK.index = Nat.card Kbar := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.liftEquiv NK hψ_surj hψ_ker).toEquiv
  have hNK_ndvd : ¬ p ∣ NK.index := hNK_idx.symm ▸ hKbar_ndvd
  let N_syl : Sylow p K := hNK_p.toSylow hNK_ndvd
  have hN_syl_cent : Subgroup.normalizer (N_syl : Set K) ≤ Subgroup.centralizer (N_syl : Set K) := by
    intro x _ y hy
    have hyN : (y : G) ∈ N := hy
    have hxC : (x : G) ∈ Subgroup.centralizer (N : Set G) :=
      hN_cent.symm ▸ Subgroup.mem_top (x : G)
    exact Subtype.ext (hxC (y : G) hyN)
  have hcomp := MonoidHom.ker_transferSylow_isComplement' N_syl hN_syl_cent
  have hL0 := not_dvd_card_and_isPGroup_of_isComplement' hcomp
  exact exists_normal_complement_of_normal_subgroup hGK_p hL0.1 hL0.2 P

private lemma lt_inf_normalizer_of_lt {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {P D : Subgroup G} (hP : IsPGroup p P) (hDP : D < P) :
    D < P ⊓ Subgroup.normalizer (D : Set G) := by
  haveI : Group.IsNilpotent P := hP.isNilpotent
  have hnc : NormalizerCondition P := Group.normalizerCondition_of_isNilpotent
  have hD_lt_top : D.subgroupOf P < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [Subgroup.subgroupOf_eq_top] at htop
    exact hDP.not_ge htop
  have hlt := hnc (D.subgroupOf P) hD_lt_top
  rw [← Subgroup.subgroupOf_normalizer_eq hDP.le] at hlt
  have hle : D ≤ P ⊓ Subgroup.normalizer (D : Set G) := le_inf hDP.le Subgroup.le_normalizer
  refine lt_of_le_of_ne hle fun heq => hlt.ne (le_antisymm hlt.le ?_)
  intro x hx
  have hxmem : (x : G) ∈ P ⊓ Subgroup.normalizer (D : Set G) := ⟨x.2, hx⟩
  rw [← heq] at hxmem
  exact hxmem

private lemma exists_mul_mem_centralizer_of_mem_normalizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] (hF : FrobeniusCond p G)
    (P : Sylow p G) (hPne : (P : Subgroup G) ≠ ⊥)
    {g : G} (hg : g ∈ Subgroup.normalizer (P : Set G)) :
    ∃ u ∈ (P : Subgroup G), ∃ c ∈ Subgroup.centralizer (P : Set G), g = u * c := by
  let N : Subgroup G := Subgroup.normalizer (P : Set G)
  let C : Subgroup G := Subgroup.centralizer (P : Set G)
  let PN : Subgroup N := (P : Subgroup G).subgroupOf N
  let CN : Subgroup N := C.subgroupOf N
  haveI : CN.Normal := Subgroup.normal_subgroupOf_centralizer_normalizer (P : Set G)
  have hP_le_N : (P : Subgroup G) ≤ N := Subgroup.le_normalizer
  have hPN_ndvd : ¬ p ∣ PN.index := (P.subtype hP_le_N).not_dvd_index
  have hsup_ndvd : ¬ p ∣ (PN ⊔ CN).index := fun h =>
    hPN_ndvd (h.trans (Subgroup.index_dvd_of_le le_sup_left))
  have hNC_p : IsPGroup p (N ⧸ CN) := hF (P : Subgroup G) P.isPGroup' hPne
  obtain ⟨k, hk⟩ := hNC_p.exists_card_eq
  have hsup_dvd : (PN ⊔ CN).index ∣ p ^ k := by
    rw [← hk, ← Subgroup.index_eq_card]
    exact Subgroup.index_dvd_of_le le_sup_right
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).mp hsup_dvd
  have hj0 : j = 0 := by
    by_contra hjne
    exact hsup_ndvd (hj ▸ dvd_pow_self p hjne)
  have hsup_top : PN ⊔ CN = ⊤ := by
    rw [← Subgroup.index_eq_one, hj, hj0, pow_zero]
  have hg_mem : (⟨g, hg⟩ : N) ∈ ((PN ⊔ CN : Subgroup N) : Set N) := by
    rw [hsup_top]
    trivial
  rw [Subgroup.mul_normal PN CN] at hg_mem
  obtain ⟨u, hu, c, hc, huc⟩ := Set.mem_mul.mp hg_mem
  exact ⟨u.1, hu, c.1, hc, (congrArg Subtype.val huc).symm⟩

private lemma control_of_fusion {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hF : FrobeniusCond p G)
    (h_no_normal : ∀ N : Subgroup G, IsPGroup p N → N.Normal → N = ⊥)
    (h_proper : ∀ M : Subgroup G, M ≠ ⊤ →
      ∃ (K : Subgroup M) (_ : K.Normal), ¬ p ∣ Nat.card K ∧ IsPGroup p (M ⧸ K))
    (P : Sylow p G) (hPne : (P : Subgroup G) ≠ ⊥) :
    ∀ (g a : G), a ∈ P → g * a * g⁻¹ ∈ P → ∃ u ∈ (P : Subgroup G), u * a * u⁻¹ = g * a * g⁻¹ := by
  suffices h : ∀ (m : ℕ) (g a : G),
      Nat.card (P : Subgroup G) -
        Nat.card (((P : Subgroup G) ⊓ ((g • P : Sylow p G) : Subgroup G) : Subgroup G)) = m →
      a ∈ P → g * a * g⁻¹ ∈ P → ∃ u ∈ (P : Subgroup G), u * a * u⁻¹ = g * a * g⁻¹ by
    exact fun g a ha hga => h _ g a rfl ha hga
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro g a hm ha hga
    set Q : Sylow p G := g • P
    set D : Subgroup G := (P : Subgroup G) ⊓ (Q : Subgroup G)
    set b : G := g * a * g⁻¹
    by_cases hb1 : b = 1
    · have ha1 : a = 1 := by
        have h1 : g⁻¹ * b * g = a := by dsimp only [b]; group
        rw [hb1, mul_one, inv_mul_cancel] at h1
        exact h1.symm
      exact ⟨1, (P : Subgroup G).one_mem, by rw [ha1, hb1, mul_one, mul_inv_cancel]⟩
    have hbQ : b ∈ (Q : Subgroup G) := by
      dsimp only [Q]
      rw [mem_smul_sylow_iff]
      have h1 : g⁻¹ * b * g = a := by dsimp only [b]; group
      rw [h1]
      exact ha
    have hbD : b ∈ D := ⟨hga, hbQ⟩
    have hDne : D ≠ ⊥ := by
      intro hbot
      rw [hbot, Subgroup.mem_bot] at hbD
      exact hb1 hbD
    have hD_p : IsPGroup p D := P.isPGroup'.to_inf_left
    by_cases hDP : D = (P : Subgroup G)
    · have hPQ : (P : Subgroup G) ≤ (Q : Subgroup G) := hDP ▸ inf_le_right
      have hQeq : Q = P := Sylow.ext (P.is_maximal' Q.isPGroup' hPQ)
      have hgN : g ∈ Subgroup.normalizer (P : Set G) :=
        Sylow.smul_eq_iff_mem_normalizer.mp hQeq
      obtain ⟨u, huP, c, hcC, rfl⟩ :=
        exists_mul_mem_centralizer_of_mem_normalizer hF P hPne hgN
      refine ⟨u, huP, ?_⟩
      have hca : c * a * c⁻¹ = a := by
        rw [← hcC a ha, mul_inv_cancel_right]
      calc u * a * u⁻¹ = u * (c * a * c⁻¹) * u⁻¹ := by rw [hca]
        _ = (u * c) * a * (u * c)⁻¹ := by group
    · have hD_lt_P : D < (P : Subgroup G) := lt_of_le_of_ne inf_le_left hDP
      have hD_lt_Q : D < (Q : Subgroup G) := by
        refine lt_of_le_of_ne inf_le_right fun hDQ => hDP ?_
        have hcardQ : Nat.card (Q : Subgroup G) = Nat.card (P : Subgroup G) :=
          Nat.card_congr (P.equivSMul g).symm.toEquiv
        exact Subgroup.eq_of_le_of_card_ge inf_le_left (hcardQ ▸ hDQ ▸ le_rfl)
      have hM_ne : Subgroup.normalizer (D : Set G) ≠ ⊤ := by
        intro htop
        exact hDne (h_no_normal D hD_p (Subgroup.normalizer_eq_top_iff.mp htop))
      set M : Subgroup G := Subgroup.normalizer (D : Set G)
      obtain ⟨KM, hKM_norm, hKM_ndvd, hKM_quot⟩ := h_proper M hM_ne
      haveI : KM.Normal := hKM_norm
      haveI : ((Subgroup.centralizer (D : Set G)).subgroupOf M).Normal :=
        Subgroup.normal_subgroupOf_centralizer_normalizer (D : Set G)
      have hKM_cent : ∀ k ∈ KM, (k : G) ∈ Subgroup.centralizer (D : Set G) := by
        intro k hk
        have hMD : IsPGroup p (M ⧸ (Subgroup.centralizer (D : Set G)).subgroupOf M) :=
          hF D hD_p hDne
        have hk_mem : k ∈ (Subgroup.centralizer (D : Set G)).subgroupOf M := by
          apply mem_of_not_dvd_orderOf_of_isPGroup_quotient hMD
          intro hdvd
          exact hKM_ndvd (hdvd.trans (KM.orderOf_dvd_natCard hk))
        exact hk_mem
      let S : Sylow p M := default
      have hKS : Subgroup.IsComplement' KM (S : Subgroup M) :=
        isComplement'_sylow_of_normal hKM_ndvd hKM_quot S
      obtain ⟨R, hSR⟩ := (S.isPGroup'.map M.subtype).exists_le_sylow
      have hconj_into_R : ∀ (U : Subgroup G), IsPGroup p U → U ≤ M →
          ∃ x ∈ Subgroup.centralizer (D : Set G), ∀ u ∈ U, x * u * x⁻¹ ∈ (R : Subgroup G) := by
        intro U hU_p hUM
        obtain ⟨S', hUS'⟩ := (hU_p.comap_subtype (K := M)).exists_le_sylow
        obtain ⟨y, hy⟩ := MulAction.exists_smul_eq M S' S
        obtain ⟨⟨s, k⟩, hsk⟩ := (hKS.symm.existsUnique y).exists
        have hks : k.1 • S' = S := by
          have h1 : s.1 • (k.1 • S') = S := by
            rw [← mul_smul, hsk, hy]
          have h2 : s.1⁻¹ • S = S :=
            Sylow.smul_eq_iff_mem_normalizer.mpr
              (Subgroup.le_normalizer ((S : Subgroup M).inv_mem s.2))
          calc k.1 • S' = s.1⁻¹ • (s.1 • (k.1 • S')) := (inv_smul_smul s.1 _).symm
            _ = s.1⁻¹ • S := by rw [h1]
            _ = S := h2
        refine ⟨k.1.1, hKM_cent k.1 k.2, fun u hu => ?_⟩
        have huS' : (⟨u, hUM hu⟩ : M) ∈ (S' : Subgroup M) := hUS' hu
        have hkuS : k.1 * ⟨u, hUM hu⟩ * k.1⁻¹ ∈ (S : Subgroup M) := by
          rw [← hks, mem_smul_sylow_iff]
          simpa [mul_assoc] using huS'
        exact hSR (Subgroup.mem_map_of_mem M.subtype hkuS)
      set NP : Subgroup G := (P : Subgroup G) ⊓ M
      set NQ : Subgroup G := (Q : Subgroup G) ⊓ M
      have hD_lt_NP : D < NP := lt_inf_normalizer_of_lt P.isPGroup' hD_lt_P
      have hD_lt_NQ : D < NQ := lt_inf_normalizer_of_lt Q.isPGroup' hD_lt_Q
      obtain ⟨x₁, hx₁C, hx₁R⟩ := hconj_into_R NP P.isPGroup'.to_inf_left inf_le_right
      obtain ⟨x₂, hx₂C, hx₂R⟩ := hconj_into_R NQ Q.isPGroup'.to_inf_left inf_le_right
      set R' : Sylow p G := x₁⁻¹ • R
      set x : G := x₁⁻¹ * x₂
      have hxC : x ∈ Subgroup.centralizer (D : Set G) :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ hx₁C) hx₂C
      have hxb : x * b * x⁻¹ = b := by
        rw [← hxC b hbD, mul_inv_cancel_right]
      have hNP_le : NP ≤ (P : Subgroup G) ⊓ (R' : Subgroup G) := by
        refine le_inf inf_le_left fun u hu => ?_
        dsimp only [R']
        rw [mem_smul_sylow_iff, inv_inv]
        exact hx₁R u hu
      obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G P R'
      have hcardD_lt_P : Nat.card D < Nat.card (P : Subgroup G) := card_lt_card_of_lt hD_lt_P
      have hcard_hP : Nat.card D <
          Nat.card (((P : Subgroup G) ⊓ ((h • P : Sylow p G) : Subgroup G) : Subgroup G)) := by
        rw [hh]
        exact lt_of_lt_of_le (card_lt_card_of_lt hD_lt_NP) (Subgroup.card_le_of_le hNP_le)
      set g' : G := h⁻¹ * x * g
      have hg'a : g' * a * g'⁻¹ = h⁻¹ * b * h := by
        calc g' * a * g'⁻¹ = h⁻¹ * (x * b * x⁻¹) * h := by dsimp only [g', b]; group
          _ = h⁻¹ * b * h := by rw [hxb]
      have hbh_mem_P : h⁻¹ * b * h ∈ (P : Subgroup G) := by
        rw [← mem_smul_sylow_iff, hh]
        exact (hNP_le (hD_lt_NP.le hbD)).2
      have hNQ_map_le : NQ.map (MulAut.conj (h⁻¹ * x)).toMonoidHom ≤
          (P : Subgroup G) ⊓ ((g' • P : Sylow p G) : Subgroup G) := by
        rintro - ⟨u, hu, rfl⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        refine ⟨?_, ?_⟩
        · change (h⁻¹ * x) * u * (h⁻¹ * x)⁻¹ ∈ (P : Subgroup G)
          have heq1 : (h⁻¹ * x) * u * (h⁻¹ * x)⁻¹ = h⁻¹ * (x * u * x⁻¹) * h := by group
          rw [heq1, ← mem_smul_sylow_iff, hh]
          dsimp only [R']
          rw [mem_smul_sylow_iff, inv_inv]
          have heq2 : x₁ * (x * u * x⁻¹) * x₁⁻¹ = x₂ * u * x₂⁻¹ := by dsimp only [x]; group
          rw [heq2]
          exact hx₂R u hu
        · change (h⁻¹ * x) * u * (h⁻¹ * x)⁻¹ ∈ ((g' • P : Sylow p G) : Subgroup G)
          rw [mem_smul_sylow_iff]
          have heq3 : g'⁻¹ * ((h⁻¹ * x) * u * (h⁻¹ * x)⁻¹) * g' = g⁻¹ * u * g := by
            dsimp only [g']; group
          rw [heq3, ← mem_smul_sylow_iff]
          exact hu.1
      have hcard_g'P : Nat.card D <
          Nat.card (((P : Subgroup G) ⊓ ((g' • P : Sylow p G) : Subgroup G) : Subgroup G)) := by
        calc Nat.card D < Nat.card NQ := card_lt_card_of_lt hD_lt_NQ
          _ = Nat.card (NQ.map (MulAut.conj (h⁻¹ * x)).toMonoidHom) :=
              (Subgroup.card_map_of_injective (MulAut.conj (h⁻¹ * x)).injective).symm
          _ ≤ Nat.card (((P : Subgroup G) ⊓ ((g' • P : Sylow p G) : Subgroup G) : Subgroup G)) :=
              Subgroup.card_le_of_le hNQ_map_le
      obtain ⟨u₁, hu₁P, hu₁⟩ := ih _ (by omega) g' a rfl ha (hg'a.symm ▸ hbh_mem_P)
      have hbh_conj : h * (h⁻¹ * b * h) * h⁻¹ = b := by group
      obtain ⟨u₂, hu₂P, hu₂⟩ := ih _ (by omega) h (h⁻¹ * b * h) rfl hbh_mem_P (hbh_conj.symm ▸ hga)
      refine ⟨u₂ * u₁, (P : Subgroup G).mul_mem hu₂P hu₁P, ?_⟩
      calc (u₂ * u₁) * a * (u₂ * u₁)⁻¹ = u₂ * (u₁ * a * u₁⁻¹) * u₂⁻¹ := by group
        _ = u₂ * (h⁻¹ * b * h) * u₂⁻¹ := by rw [hu₁, hg'a]
        _ = b := by rw [hu₂, hbh_conj]

private lemma exists_normal_complement_of_fusion {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime]
    (h_proper : ∀ M : Subgroup G, M ≠ ⊤ →
      ∃ (K : Subgroup M) (_ : K.Normal), ¬ p ∣ Nat.card K ∧ IsPGroup p (M ⧸ K))
    (P : Sylow p G) (hPne : (P : Subgroup G) ≠ ⊥)
    (h_fusion : ∀ (g a : G), a ∈ P → g * a * g⁻¹ ∈ P →
      ∃ u ∈ (P : Subgroup G), u * a * u⁻¹ = g * a * g⁻¹) :
    ∃ K : Subgroup G, K.Normal ∧ Subgroup.IsComplement' K (P : Subgroup G) := by
  let ϕ : (P : Subgroup G) →* Abelianization (P : Subgroup G) := Abelianization.of
  let τ : G →* Abelianization (P : Subgroup G) := MonoidHom.transfer ϕ
  have hτ_eq : ∀ x : (P : Subgroup G), τ (x : G) = ϕ x ^ (P : Subgroup G).index := by
    intro x
    classical
    letI : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers (x : G)) (G ⧸ (P : Subgroup G)))) :=
      Fintype.ofFinite _
    rw [show τ (x : G) = MonoidHom.transfer ϕ (x : G) from rfl]
    rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
    have hterm : ∀ q : Quotient (MulAction.orbitRel (Subgroup.zpowers (x : G)) (G ⧸ (P : Subgroup G))),
        ϕ ⟨q.out.out⁻¹ * (x : G) ^ Function.minimalPeriod ((x : G) • ·) q.out * q.out.out,
            QuotientGroup.out_conj_pow_minimalPeriod_mem (P : Subgroup G) (x : G) q.out⟩ =
          ϕ x ^ Function.minimalPeriod ((x : G) • ·) q.out := by
      intro q
      set k := Function.minimalPeriod ((x : G) • ·) q.out
      have hmem : q.out.out⁻¹ * (x : G) ^ k * q.out.out ∈ (P : Subgroup G) :=
        QuotientGroup.out_conj_pow_minimalPeriod_mem (P : Subgroup G) (x : G) q.out
      have hpow : (x : G) ^ k ∈ (P : Subgroup G) := (P : Subgroup G).pow_mem x.2 k
      have hconj : q.out.out⁻¹ * (x : G) ^ k * (q.out.out⁻¹)⁻¹ ∈ (P : Subgroup G) := by
        simpa using hmem
      obtain ⟨u, huP, hu⟩ := h_fusion q.out.out⁻¹ ((x : G) ^ k) hpow hconj
      have heq : (⟨q.out.out⁻¹ * (x : G) ^ k * q.out.out, hmem⟩ : (P : Subgroup G)) =
          ⟨u, huP⟩ * x ^ k * ⟨u, huP⟩⁻¹ := by
        ext
        simpa using hu.symm
      rw [heq, map_mul, map_mul, map_inv, map_pow, mul_right_comm, mul_inv_cancel, one_mul]
    simp_rw [hterm]
    rw [Finset.prod_pow_eq_pow_sum, ← Subgroup.index_eq_sum_minimalPeriod (P : Subgroup G) (x : G)]
  have hAbP : IsPGroup p (Abelianization (P : Subgroup G)) :=
    P.isPGroup'.of_surjective ϕ fun q => QuotientGroup.induction_on q fun g => ⟨g, rfl⟩
  have hker_ne : τ.ker ≠ ⊤ := by
    haveI : Nontrivial (P : Subgroup G) := (Subgroup.nontrivial_iff_ne_bot _).mpr hPne
    haveI : Group.IsNilpotent (P : Subgroup G) := P.isPGroup'.isNilpotent
    have hcomm_ne : commutator (P : Subgroup G) ≠ ⊤ :=
      (Group.IsSolvable.commutator_lt_top_of_nontrivial (P : Subgroup G)).ne
    have ⟨x, hx⟩ : ∃ x : (P : Subgroup G), x ∉ commutator (P : Subgroup G) :=
      Classical.not_forall.mp (mt (Subgroup.eq_top_iff' _).mpr hcomm_ne)
    have hϕx : ϕ x ≠ 1 := by
      intro h1
      apply hx
      rw [← Abelianization.ker_of (P : Subgroup G)]
      exact h1
    intro htop
    have hτx : τ (x : G) = 1 := by
      have : (x : G) ∈ τ.ker := htop.symm ▸ Subgroup.mem_top (x : G)
      exact this
    rw [hτ_eq x] at hτx
    have hinj : Function.Injective (hAbP.powEquiv' P.not_dvd_index) :=
      (hAbP.powEquiv' P.not_dvd_index).injective
    apply hϕx
    apply hinj
    change ϕ x ^ (P : Subgroup G).index =
      (1 : Abelianization (P : Subgroup G)) ^ (P : Subgroup G).index
    rw [hτx, one_pow]
  have hquot_p : IsPGroup p (G ⧸ τ.ker) :=
    hAbP.of_injective (QuotientGroup.kerLift τ) (QuotientGroup.kerLift_injective τ)
  obtain ⟨K₀, hK₀_norm, hK₀_ndvd, hK₀_quot⟩ := h_proper τ.ker hker_ne
  haveI : K₀.Normal := hK₀_norm
  exact exists_normal_complement_of_normal_subgroup hquot_p hK₀_ndvd hK₀_quot P

theorem frobenius_aux :
    ∀ (n : ℕ) (G : Type) [Group G] [Finite G], Nat.card G = n →
      ∀ (p : ℕ) [Fact p.Prime], FrobeniusCond p G →
      ∀ (P : Sylow p G), ∃ K : Subgroup G, K.Normal ∧ Subgroup.IsComplement' K (P : Subgroup G) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ _ hcard p _ hF P
    by_cases hPbot : (P : Subgroup G) = ⊥
    · refine ⟨⊤, inferInstance, ?_⟩
      rw [hPbot]
      exact Subgroup.isComplement'_top_bot
    have h_proper : ∀ M : Subgroup G, M ≠ ⊤ →
        ∃ (K : Subgroup M) (_ : K.Normal), ¬ p ∣ Nat.card K ∧ IsPGroup p (M ⧸ K) := by
      intro M hM
      have hlt : Nat.card M < n := hcard ▸ card_subgroup_lt_of_ne_top hM
      let PM : Sylow p M := default
      obtain ⟨K, hKn, hKcomp⟩ := ih (Nat.card M) hlt M rfl p (frobeniusCond_subgroup hF M) PM
      haveI : K.Normal := hKn
      have hprops := not_dvd_card_and_isPGroup_of_isComplement' hKcomp
      exact ⟨K, hKn, hprops.1, hprops.2⟩
    by_cases hex : ∃ N : Subgroup G, IsPGroup p N ∧ N.Normal ∧ N ≠ ⊥
    · obtain ⟨N, hN_p, hN_norm, hN_ne⟩ := hex
      haveI : N.Normal := hN_norm
      have hGC_p : IsPGroup p (G ⧸ Subgroup.centralizer (N : Set G)) :=
        isPGroup_quotient_centralizer_of_normal hF hN_p hN_ne
      by_cases hCtop : Subgroup.centralizer (N : Set G) = ⊤
      · have hlt : Nat.card (G ⧸ N) < n := hcard ▸ card_quotient_lt_of_ne_bot hN_ne
        let PQ : Sylow p (G ⧸ N) := default
        obtain ⟨Kbar, hKbar_norm, hKbar_comp⟩ :=
          ih (Nat.card (G ⧸ N)) hlt (G ⧸ N) rfl p (frobeniusCond_quotient hF hN_p hN_ne) PQ
        haveI : Kbar.Normal := hKbar_norm
        have hKbar_props := not_dvd_card_and_isPGroup_of_isComplement' hKbar_comp
        exact exists_normal_complement_of_central_p_subgroup hN_p hCtop
          hKbar_props.1 hKbar_props.2 P
      · obtain ⟨K₀, hK₀_norm, hK₀_ndvd, hK₀_quot⟩ :=
          h_proper (Subgroup.centralizer (N : Set G)) hCtop
        haveI : K₀.Normal := hK₀_norm
        exact exists_normal_complement_of_normal_subgroup hGC_p hK₀_ndvd hK₀_quot P
    · have h_no_normal : ∀ N : Subgroup G, IsPGroup p N → N.Normal → N = ⊥ := by
        intro N hN_p hN_norm
        by_contra hN_ne
        exact hex ⟨N, hN_p, hN_norm, hN_ne⟩
      have h_fusion := control_of_fusion hF h_no_normal h_proper P hPbot
      exact exists_normal_complement_of_fusion h_proper P hPbot h_fusion

end OMA.S_mo_416995_proof

theorem OMA.solution : type_of% @OMA.S_mo_416995.main := by
  intro G _ _ p _ hF P
  exact OMA.S_mo_416995_proof.frobenius_aux (Nat.card G) G rfl p hF P
