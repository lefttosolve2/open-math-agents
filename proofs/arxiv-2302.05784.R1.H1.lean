import OMAReductions.R_arxiv_2302_05784_R1
import Mathlib

-- Step: arxiv-2302.05784.R1.H1
-- Credit: @flash631

open OMA.S_arxiv_2302_05784

/-! ### Module 0: Core definitions and basic equivalences -/

private noncomputable def cycCount (G : Type) [Group G] : ℕ :=
  Set.ncard {H : Subgroup G | IsCyclic H}

private def IsCycEdge {G : Type} [Group G] (p : Subgroup G × Subgroup G) : Prop :=
  IsCyclic p.1 ∧ IsCyclic p.2 ∧ p.1 < p.2 ∧
    ¬ ∃ K : Subgroup G, IsCyclic K ∧ p.1 < K ∧ K < p.2

private lemma edgeCount_eq_ncard (G : Type) [Group G] :
    edgeCount G = Set.ncard {p : Subgroup G × Subgroup G | IsCycEdge p} := rfl

private lemma cycCount_eq_natCard (G : Type) [Group G] :
    cycCount G = Nat.card {H : Subgroup G // IsCyclic H} := by
  rw [cycCount, ← Nat.card_coe_set_eq]
  rfl

private lemma edgeCount_eq_natCard (G : Type) [Group G] :
    edgeCount G = Nat.card {p : Subgroup G × Subgroup G // IsCycEdge p} := by
  rw [edgeCount_eq_ncard, ← Nat.card_coe_set_eq]
  rfl

private lemma finite_subgroup (G : Type) [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

private lemma card_mult_zmod {n : ℕ} (hn : n ≠ 0) :
    Nat.card (Multiplicative (ZMod n)) = n := by
  haveI : NeZero n := ⟨hn⟩
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]

private def multZModChineseRemainder {m n : ℕ} (h : m.Coprime n) :
    Multiplicative (ZMod (m * n)) ≃* Multiplicative (ZMod m) × Multiplicative (ZMod n) where
  toFun x :=
    (Multiplicative.ofAdd (ZMod.chineseRemainder h x.toAdd).1,
     Multiplicative.ofAdd (ZMod.chineseRemainder h x.toAdd).2)
  invFun p :=
    Multiplicative.ofAdd ((ZMod.chineseRemainder h).symm (p.1.toAdd, p.2.toAdd))
  left_inv x := by
    simp only [Multiplicative.toAdd_ofAdd]
    change Multiplicative.ofAdd ((ZMod.chineseRemainder h).symm (ZMod.chineseRemainder h x.toAdd)) = x
    rw [RingEquiv.symm_apply_apply, Multiplicative.ofAdd_toAdd]
  right_inv p := by
    apply Prod.ext
    · simp only [Multiplicative.toAdd_ofAdd]
      change Multiplicative.ofAdd ((ZMod.chineseRemainder h) ((ZMod.chineseRemainder h).symm (p.1.toAdd, p.2.toAdd))).1 = p.1
      rw [RingEquiv.apply_symm_apply, Multiplicative.ofAdd_toAdd]
    · simp only [Multiplicative.toAdd_ofAdd]
      change Multiplicative.ofAdd ((ZMod.chineseRemainder h) ((ZMod.chineseRemainder h).symm (p.1.toAdd, p.2.toAdd))).2 = p.2
      rw [RingEquiv.apply_symm_apply, Multiplicative.ofAdd_toAdd]
  map_mul' x y := by
    apply Prod.ext
    · change Multiplicative.ofAdd (ZMod.chineseRemainder h (x.toAdd + y.toAdd)).1 =
        Multiplicative.ofAdd (ZMod.chineseRemainder h x.toAdd).1 *
        Multiplicative.ofAdd (ZMod.chineseRemainder h y.toAdd).1
      rw [map_add, ← Multiplicative.ofAdd_add]
      rfl
    · change Multiplicative.ofAdd (ZMod.chineseRemainder h (x.toAdd + y.toAdd)).2 =
        Multiplicative.ofAdd (ZMod.chineseRemainder h x.toAdd).2 *
        Multiplicative.ofAdd (ZMod.chineseRemainder h y.toAdd).2
      rw [map_add, ← Multiplicative.ofAdd_add]
      rfl

/-! ### Module 1: MulEquiv invariance -/

private lemma map_symm_map {G H : Type} [Group G] [Group H] (e : G ≃* H) (K : Subgroup G) :
    (K.map e.toMonoidHom).map e.symm.toMonoidHom = K := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa [e.symm_apply_apply] using hz
  · intro hx
    exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩

private lemma map_map_symm {G H : Type} [Group G] [Group H] (e : G ≃* H) (L : Subgroup H) :
    (L.map e.symm.toMonoidHom).map e.toMonoidHom = L :=
  map_symm_map e.symm L

private lemma map_le_map_iff {G H : Type} [Group G] [Group H] (e : G ≃* H)
    {K₁ K₂ : Subgroup G} :
    K₁.map e.toMonoidHom ≤ K₂.map e.toMonoidHom ↔ K₁ ≤ K₂ := by
  constructor
  · intro h x hx
    have hmem : e x ∈ K₁.map e.toMonoidHom := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (h hmem)
    exact (e.injective hyx) ▸ hy
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    exact Subgroup.mem_map.mpr ⟨x, h hx, rfl⟩

private lemma map_lt_map_iff {G H : Type} [Group G] [Group H] (e : G ≃* H)
    {K₁ K₂ : Subgroup G} :
    K₁.map e.toMonoidHom < K₂.map e.toMonoidHom ↔ K₁ < K₂ := by
  simp only [lt_iff_le_not_ge, map_le_map_iff]

private lemma isCyclic_map_iff {G H : Type} [Group G] [Group H] (e : G ≃* H) (K : Subgroup G) :
    IsCyclic (K.map e.toMonoidHom) ↔ IsCyclic K := by
  constructor
  · intro hK
    let φ : K.map e.toMonoidHom →* K :=
      { toFun := fun y => ⟨e.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.2
          have hx' : e.symm y.1 = x := by
            rw [← hxy]
            exact e.symm_apply_apply x
          exact hx' ▸ hx⟩
        map_one' := by
          ext
          exact e.symm.map_one
        map_mul' := fun y₁ y₂ => by
          ext
          exact e.symm.map_mul y₁.1 y₂.1 }
    apply isCyclic_of_surjective φ
    intro x
    refine ⟨⟨e x.1, Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩, ?_⟩
    ext
    exact e.symm_apply_apply x.1
  · intro hK
    let ψ : K →* K.map e.toMonoidHom :=
      { toFun := fun x => ⟨e x.1, Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        map_one' := by
          ext
          exact e.map_one
        map_mul' := fun x₁ x₂ => by
          ext
          exact e.map_mul x₁.1 x₂.1 }
    apply isCyclic_of_surjective ψ
    intro y
    obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.2
    refine ⟨⟨x, hx⟩, ?_⟩
    ext
    exact hxy

private lemma isCycEdge_map_iff {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (p : Subgroup G × Subgroup G) :
    IsCycEdge (p.1.map e.toMonoidHom, p.2.map e.toMonoidHom) ↔ IsCycEdge p := by
  simp only [IsCycEdge, isCyclic_map_iff, map_lt_map_iff]
  constructor
  · rintro ⟨h1, h2, hlt, hno⟩
    refine ⟨h1, h2, hlt, ?_⟩
    rintro ⟨K, hK, h1K, hK2⟩
    exact hno ⟨K.map e.toMonoidHom, (isCyclic_map_iff e K).mpr hK,
      (map_lt_map_iff e).mpr h1K, (map_lt_map_iff e).mpr hK2⟩
  · rintro ⟨h1, h2, hlt, hno⟩
    refine ⟨h1, h2, hlt, ?_⟩
    rintro ⟨L, hL, h1L, hL2⟩
    have heq : L = (L.map e.symm.toMonoidHom).map e.toMonoidHom := (map_map_symm e L).symm
    have hLc : IsCyclic (L.map e.symm.toMonoidHom) := (isCyclic_map_iff e.symm L).mpr hL
    have h1' : p.1 < L.map e.symm.toMonoidHom := by
      rw [← map_lt_map_iff e, ← heq]
      exact h1L
    have h2' : L.map e.symm.toMonoidHom < p.2 := by
      rw [← map_lt_map_iff e, ← heq]
      exact hL2
    exact hno ⟨L.map e.symm.toMonoidHom, hLc, h1', h2'⟩

private lemma cycCount_of_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    cycCount G = cycCount H := by
  rw [cycCount_eq_natCard, cycCount_eq_natCard]
  refine Nat.card_congr
    { toFun := fun K => ⟨K.1.map e.toMonoidHom, (isCyclic_map_iff e K.1).mpr K.2⟩
      invFun := fun L => ⟨L.1.map e.symm.toMonoidHom, (isCyclic_map_iff e.symm L.1).mpr L.2⟩
      left_inv := fun K => Subtype.ext (map_symm_map e K.1)
      right_inv := fun L => Subtype.ext (map_map_symm e L.1) }

private lemma edgeCount_of_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    edgeCount G = edgeCount H := by
  rw [edgeCount_eq_natCard, edgeCount_eq_natCard]
  refine Nat.card_congr
    { toFun := fun q =>
        ⟨(q.1.1.map e.toMonoidHom, q.1.2.map e.toMonoidHom),
          (isCycEdge_map_iff e q.1).mpr q.2⟩
      invFun := fun q =>
        ⟨(q.1.1.map e.symm.toMonoidHom, q.1.2.map e.symm.toMonoidHom),
          (isCycEdge_map_iff e.symm q.1).mpr q.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext (map_symm_map e q.1.1) (map_symm_map e q.1.2))
      right_inv := fun q => Subtype.ext (Prod.ext (map_map_symm e q.1.1) (map_map_symm e q.1.2)) }

/-! ### Module 2: Coprime direct product -/

private def prodSubgroupEquiv {A B : Type} [Group A] [Group B]
    (H₁ : Subgroup A) (H₂ : Subgroup B) : (H₁.prod H₂ : Subgroup (A × B)) ≃* H₁ × H₂ where
  toFun x := (⟨x.1.1, (Subgroup.mem_prod.mp x.2).1⟩, ⟨x.1.2, (Subgroup.mem_prod.mp x.2).2⟩)
  invFun p := ⟨(p.1.1, p.2.1), Subgroup.mem_prod.mpr ⟨p.1.2, p.2.2⟩⟩
  left_inv x := Subtype.ext (Prod.ext rfl rfl)
  right_inv p := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_mul' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

private lemma isCyclic_prod_subgroup {A B : Type} [Group A] [Finite A] [Group B] [Finite B]
    (hcop : (Nat.card A).Coprime (Nat.card B))
    {H₁ : Subgroup A} {H₂ : Subgroup B} (h1 : IsCyclic H₁) (h2 : IsCyclic H₂) :
    IsCyclic (H₁.prod H₂) := by
  haveI : IsCyclic H₁ := h1
  haveI : IsCyclic H₂ := h2
  have hdvd1 : Nat.card H₁ ∣ Nat.card A := Subgroup.card_subgroup_dvd_card H₁
  have hdvd2 : Nat.card H₂ ∣ Nat.card B := Subgroup.card_subgroup_dvd_card H₂
  have hcop' : (Nat.card H₁).Coprime (Nat.card H₂) :=
    (hcop.coprime_dvd_left hdvd1).coprime_dvd_right hdvd2
  haveI : IsCyclic (H₁ × H₂) := Group.isCyclic_prod_iff.mpr ⟨h1, h2, hcop'⟩
  exact isCyclic_of_surjective (prodSubgroupEquiv H₁ H₂).symm (prodSubgroupEquiv H₁ H₂).symm.surjective

private lemma subgroup_eq_prod_of_coprime {A B : Type} [Group A] [Finite A] [Group B] [Finite B]
    (hcop : (Nat.card A).Coprime (Nat.card B)) (H : Subgroup (A × B)) :
    H = (H.map (MonoidHom.fst A B)).prod (H.map (MonoidHom.snd A B)) := by
  ext ⟨a, b⟩
  simp only [Subgroup.mem_prod, Subgroup.mem_map, MonoidHom.coe_fst, MonoidHom.coe_snd,
    Prod.exists]
  constructor
  · intro hab
    exact ⟨⟨a, b, hab, rfl⟩, ⟨a, b, hab, rfl⟩⟩
  · rintro ⟨⟨a₁, b', hab', ha⟩, ⟨a', b₁, ha'b, hb⟩⟩
    dsimp only at ha hb
    subst ha
    subst hb
    let m : ℕ := Nat.card A
    let n : ℕ := Nat.card B
    let u : ℤ := m.gcdA n
    let v : ℤ := m.gcdB n
    have hbez : (1 : ℤ) = (m : ℤ) * u + (n : ℤ) * v := by
      have h1 : (Nat.gcd m n : ℤ) = (1 : ℤ) := by exact_mod_cast hcop.gcd_eq_one
      rw [← h1]
      exact Nat.gcd_eq_gcd_ab m n
    have hp1 : ((a, b') ^ ((n : ℤ) * v) : A × B) = (a, 1) := by
      apply Prod.ext
      · change a ^ ((n : ℤ) * v) = a
        have ha_eq : a = a ^ (1 : ℤ) := (zpow_one a).symm
        conv_rhs => rw [ha_eq, hbez, zpow_add, zpow_mul, zpow_natCast]
        have ham : a ^ m = (1 : A) := pow_card_eq_one'
        rw [ham, one_zpow, one_mul]
      · change b' ^ ((n : ℤ) * v) = (1 : B)
        rw [zpow_mul, zpow_natCast]
        have hbn : b' ^ n = (1 : B) := pow_card_eq_one'
        rw [hbn, one_zpow]
    have hp2 : ((a', b) ^ ((m : ℤ) * u) : A × B) = (1, b) := by
      apply Prod.ext
      · change a' ^ ((m : ℤ) * u) = (1 : A)
        rw [zpow_mul, zpow_natCast]
        have ham : a' ^ m = (1 : A) := pow_card_eq_one'
        rw [ham, one_zpow]
      · change b ^ ((m : ℤ) * u) = b
        have hb_eq : b = b ^ (1 : ℤ) := (zpow_one b).symm
        conv_rhs => rw [hb_eq, hbez, zpow_add, zpow_mul b (n : ℤ) v, zpow_natCast]
        have hbn : b ^ n = (1 : B) := pow_card_eq_one'
        rw [hbn, one_zpow, mul_one]
    have hleft : ((a, 1) : A × B) ∈ H := hp1 ▸ H.zpow_mem hab' ((n : ℤ) * v)
    have hright : ((1, b) : A × B) ∈ H := hp2 ▸ H.zpow_mem ha'b ((m : ℤ) * u)
    have hmul : ((a, 1) : A × B) * (1, b) = (a, b) := Prod.ext (mul_one a) (one_mul b)
    exact hmul ▸ H.mul_mem hleft hright

private lemma isCyclic_map_fst {A B : Type} [Group A] [Group B]
    {H : Subgroup (A × B)} (hH : IsCyclic H) : IsCyclic (H.map (MonoidHom.fst A B)) := by
  haveI : IsCyclic H := hH
  let φ : H →* H.map (MonoidHom.fst A B) :=
    { toFun := fun x => ⟨x.1.1, Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  apply isCyclic_of_surjective φ
  rintro ⟨a, ha⟩
  obtain ⟨⟨a', b'⟩, hx, ha'⟩ := Subgroup.mem_map.mp ha
  exact ⟨⟨(a', b'), hx⟩, Subtype.ext ha'⟩

private lemma isCyclic_map_snd {A B : Type} [Group A] [Group B]
    {H : Subgroup (A × B)} (hH : IsCyclic H) : IsCyclic (H.map (MonoidHom.snd A B)) := by
  haveI : IsCyclic H := hH
  let φ : H →* H.map (MonoidHom.snd A B) :=
    { toFun := fun x => ⟨x.1.2, Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  apply isCyclic_of_surjective φ
  rintro ⟨b, hb⟩
  obtain ⟨⟨a', b'⟩, hx, hb'⟩ := Subgroup.mem_map.mp hb
  exact ⟨⟨(a', b'), hx⟩, Subtype.ext hb'⟩

private lemma prod_le_prod_iff {A B : Type} [Group A] [Group B]
    {H₁ K₁ : Subgroup A} {H₂ K₂ : Subgroup B} :
    H₁.prod H₂ ≤ K₁.prod K₂ ↔ H₁ ≤ K₁ ∧ H₂ ≤ K₂ := by
  constructor
  · intro h
    constructor
    · intro a ha
      have ha' : (a, (1 : B)) ∈ H₁.prod H₂ := Subgroup.mem_prod.mpr ⟨ha, H₂.one_mem⟩
      exact (Subgroup.mem_prod.mp (h ha')).1
    · intro b hb
      have hb' : ((1 : A), b) ∈ H₁.prod H₂ := Subgroup.mem_prod.mpr ⟨H₁.one_mem, hb⟩
      exact (Subgroup.mem_prod.mp (h hb')).2
  · rintro ⟨h1, h2⟩ ⟨a, b⟩ hab
    exact Subgroup.mem_prod.mpr ⟨h1 (Subgroup.mem_prod.mp hab).1, h2 (Subgroup.mem_prod.mp hab).2⟩

private lemma prod_lt_prod_iff {A B : Type} [Group A] [Group B]
    {H₁ K₁ : Subgroup A} {H₂ K₂ : Subgroup B} :
    H₁.prod H₂ < K₁.prod K₂ ↔ (H₁ < K₁ ∧ H₂ ≤ K₂) ∨ (H₁ ≤ K₁ ∧ H₂ < K₂) := by
  simp only [lt_iff_le_not_ge, prod_le_prod_iff]
  tauto

private lemma map_fst_prod {A B : Type} [Group A] [Group B]
    (H₁ : Subgroup A) (H₂ : Subgroup B) :
    (H₁.prod H₂).map (MonoidHom.fst A B) = H₁ := by
  ext a
  simp only [Subgroup.mem_map, MonoidHom.coe_fst, Subgroup.mem_prod, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, _⟩, rfl⟩
    exact hx
  · intro ha
    exact ⟨a, 1, ⟨ha, H₂.one_mem⟩, rfl⟩

private lemma map_snd_prod {A B : Type} [Group A] [Group B]
    (H₁ : Subgroup A) (H₂ : Subgroup B) :
    (H₁.prod H₂).map (MonoidHom.snd A B) = H₂ := by
  ext b
  simp only [Subgroup.mem_map, MonoidHom.coe_snd, Subgroup.mem_prod, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨_, hy⟩, rfl⟩
    exact hy
  · intro hb
    exact ⟨1, b, ⟨H₁.one_mem, hb⟩, rfl⟩

private lemma cycCount_prod_of_coprime {A B : Type} [Group A] [Finite A] [Group B] [Finite B]
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    cycCount (A × B) = cycCount A * cycCount B := by
  rw [cycCount_eq_natCard, cycCount_eq_natCard, cycCount_eq_natCard, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun H =>
        (⟨H.1.map (MonoidHom.fst A B), isCyclic_map_fst H.2⟩,
         ⟨H.1.map (MonoidHom.snd A B), isCyclic_map_snd H.2⟩)
      invFun := fun p => ⟨p.1.1.prod p.2.1, isCyclic_prod_subgroup hcop p.1.2 p.2.2⟩
      left_inv := fun H => Subtype.ext (subgroup_eq_prod_of_coprime hcop H.1).symm
      right_inv := fun p =>
        Prod.ext (Subtype.ext (map_fst_prod p.1.1 p.2.1))
          (Subtype.ext (map_snd_prod p.1.1 p.2.1)) }

private lemma isCycEdge_prod_iff {A B : Type} [Group A] [Finite A] [Group B] [Finite B]
    (hcop : (Nat.card A).Coprime (Nat.card B))
    {H₁ K₁ : Subgroup A} {H₂ K₂ : Subgroup B} :
    IsCycEdge (H₁.prod H₂, K₁.prod K₂) ↔
      (IsCycEdge (H₁, K₁) ∧ IsCyclic H₂ ∧ H₂ = K₂) ∨
      (IsCyclic H₁ ∧ H₁ = K₁ ∧ IsCycEdge (H₂, K₂)) := by
  constructor
  · rintro ⟨hH, hK, hlt, hno⟩
    have hH1 : IsCyclic H₁ := by
      have h := isCyclic_map_fst hH
      rwa [map_fst_prod] at h
    have hH2 : IsCyclic H₂ := by
      have h := isCyclic_map_snd hH
      rwa [map_snd_prod] at h
    have hK1 : IsCyclic K₁ := by
      have h := isCyclic_map_fst hK
      rwa [map_fst_prod] at h
    have hK2 : IsCyclic K₂ := by
      have h := isCyclic_map_snd hK
      rwa [map_snd_prod] at h
    have hle := prod_le_prod_iff.mp hlt.le
    by_cases heq1 : H₁ = K₁
    · subst heq1
      right
      refine ⟨hH1, rfl, hH2, hK2, ?_, ?_⟩
      · rcases prod_lt_prod_iff.mp hlt with ⟨h1lt, _⟩ | ⟨_, h2lt⟩
        · exact absurd rfl h1lt.ne
        · exact h2lt
      · rintro ⟨M₂, hM₂, h1', h2'⟩
        exact hno ⟨H₁.prod M₂, isCyclic_prod_subgroup hcop hH1 hM₂,
          prod_lt_prod_iff.mpr (Or.inr ⟨le_rfl, h1'⟩),
          prod_lt_prod_iff.mpr (Or.inr ⟨le_rfl, h2'⟩)⟩
    · have h1lt : H₁ < K₁ := lt_of_le_of_ne hle.1 heq1
      have heq2 : H₂ = K₂ := by
        by_contra hne2
        have h2lt : H₂ < K₂ := lt_of_le_of_ne hle.2 hne2
        exact hno ⟨K₁.prod H₂, isCyclic_prod_subgroup hcop hK1 hH2,
          prod_lt_prod_iff.mpr (Or.inl ⟨h1lt, le_rfl⟩),
          prod_lt_prod_iff.mpr (Or.inr ⟨le_rfl, h2lt⟩)⟩
      subst heq2
      left
      refine ⟨⟨hH1, hK1, h1lt, ?_⟩, hH2, rfl⟩
      rintro ⟨M₁, hM₁, h1', h2'⟩
      exact hno ⟨M₁.prod H₂, isCyclic_prod_subgroup hcop hM₁ hH2,
        prod_lt_prod_iff.mpr (Or.inl ⟨h1', le_rfl⟩),
        prod_lt_prod_iff.mpr (Or.inl ⟨h2', le_rfl⟩)⟩
  · rintro (⟨⟨hH1, hK1, h1lt, hno1⟩, hH2, rfl⟩ | ⟨hH1, rfl, ⟨hH2, hK2, h2lt, hno2⟩⟩)
    · refine ⟨isCyclic_prod_subgroup hcop hH1 hH2, isCyclic_prod_subgroup hcop hK1 hH2,
        prod_lt_prod_iff.mpr (Or.inl ⟨h1lt, le_rfl⟩), ?_⟩
      rintro ⟨M, hM, h1M, hM2⟩
      rw [subgroup_eq_prod_of_coprime hcop M] at h1M hM2 hM
      have hM1 : IsCyclic (M.map (MonoidHom.fst A B)) := isCyclic_map_fst hM
      have h1_eq := prod_le_prod_iff.mp h1M.le
      have h2_eq := prod_le_prod_iff.mp hM2.le
      have hM2_eq : M.map (MonoidHom.snd A B) = H₂ := le_antisymm h2_eq.2 h1_eq.2
      have h1'_lt : H₁ < M.map (MonoidHom.fst A B) := by
        rcases prod_lt_prod_iff.mp h1M with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · rw [hM2_eq] at h; exact absurd rfl h.ne
      have h2'_lt : M.map (MonoidHom.fst A B) < K₁ := by
        rcases prod_lt_prod_iff.mp hM2 with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · rw [hM2_eq] at h; exact absurd rfl h.ne
      exact hno1 ⟨M.map (MonoidHom.fst A B), hM1, h1'_lt, h2'_lt⟩
    · refine ⟨isCyclic_prod_subgroup hcop hH1 hH2, isCyclic_prod_subgroup hcop hH1 hK2,
        prod_lt_prod_iff.mpr (Or.inr ⟨le_rfl, h2lt⟩), ?_⟩
      rintro ⟨M, hM, h1M, hM2⟩
      rw [subgroup_eq_prod_of_coprime hcop M] at h1M hM2 hM
      have hM2_cyc : IsCyclic (M.map (MonoidHom.snd A B)) := isCyclic_map_snd hM
      have h1_eq := prod_le_prod_iff.mp h1M.le
      have h2_eq := prod_le_prod_iff.mp hM2.le
      have hM1_eq : M.map (MonoidHom.fst A B) = H₁ := le_antisymm h2_eq.1 h1_eq.1
      have h1'_lt : H₂ < M.map (MonoidHom.snd A B) := by
        rcases prod_lt_prod_iff.mp h1M with ⟨h, _⟩ | ⟨_, h⟩
        · rw [hM1_eq] at h; exact absurd rfl h.ne
        · exact h
      have h2'_lt : M.map (MonoidHom.snd A B) < K₂ := by
        rcases prod_lt_prod_iff.mp hM2 with ⟨h, _⟩ | ⟨_, h⟩
        · rw [hM1_eq] at h; exact absurd rfl h.ne
        · exact h
      exact hno2 ⟨M.map (MonoidHom.snd A B), hM2_cyc, h1'_lt, h2'_lt⟩

private lemma edgeCount_prod_of_coprime {A B : Type} [Group A] [Finite A] [Group B] [Finite B]
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    edgeCount (A × B) = edgeCount A * cycCount B + cycCount A * edgeCount B := by
  classical
  haveI : Finite (Subgroup A) := finite_subgroup A
  haveI : Finite (Subgroup B) := finite_subgroup B
  rw [edgeCount_eq_natCard, edgeCount_eq_natCard, edgeCount_eq_natCard,
    cycCount_eq_natCard, cycCount_eq_natCard, ← Nat.card_prod, ← Nat.card_prod, ← Nat.card_sum]
  let equiv :
      {p : Subgroup (A × B) × Subgroup (A × B) // IsCycEdge p} ≃
        ({p₁ : Subgroup A × Subgroup A // IsCycEdge p₁} × {H₂ : Subgroup B // IsCyclic H₂}) ⊕
        ({H₁ : Subgroup A // IsCyclic H₁} × {p₂ : Subgroup B × Subgroup B // IsCycEdge p₂}) :=
    { toFun := fun ⟨⟨H, K⟩, hHK⟩ =>
        have hHeq := subgroup_eq_prod_of_coprime hcop H
        have hKeq := subgroup_eq_prod_of_coprime hcop K
        have hprod : IsCycEdge
            ((H.map (MonoidHom.fst A B)).prod (H.map (MonoidHom.snd A B)),
             (K.map (MonoidHom.fst A B)).prod (K.map (MonoidHom.snd A B))) := by
          rwa [← hHeq, ← hKeq]
        if h1eq : H.map (MonoidHom.fst A B) = K.map (MonoidHom.fst A B) then
          Sum.inr
            (⟨H.map (MonoidHom.fst A B), isCyclic_map_fst hHK.1⟩,
             ⟨(H.map (MonoidHom.snd A B), K.map (MonoidHom.snd A B)), by
               rcases (isCycEdge_prod_iff hcop).mp hprod with ⟨hc1, _, _⟩ | ⟨_, _, hc2⟩
               · exact absurd h1eq hc1.2.2.1.ne
               · exact hc2⟩)
        else
          Sum.inl
            (⟨(H.map (MonoidHom.fst A B), K.map (MonoidHom.fst A B)), by
               rcases (isCycEdge_prod_iff hcop).mp hprod with ⟨hc1, _, _⟩ | ⟨_, heq1, _⟩
               · exact hc1
               · exact absurd heq1 h1eq⟩,
             ⟨H.map (MonoidHom.snd A B), isCyclic_map_snd hHK.1⟩)
      invFun := fun s =>
        match s with
        | Sum.inl ⟨⟨⟨H₁, K₁⟩, h1⟩, ⟨H₂, hH₂⟩⟩ =>
          ⟨(H₁.prod H₂, K₁.prod H₂), (isCycEdge_prod_iff hcop).mpr (Or.inl ⟨h1, hH₂, rfl⟩)⟩
        | Sum.inr ⟨⟨H₁, hH₁⟩, ⟨⟨H₂, K₂⟩, h2⟩⟩ =>
          ⟨(H₁.prod H₂, H₁.prod K₂), (isCycEdge_prod_iff hcop).mpr (Or.inr ⟨hH₁, rfl, h2⟩)⟩
      left_inv := fun ⟨⟨H, K⟩, hHK⟩ => by
        dsimp only
        by_cases h1eq : H.map (MonoidHom.fst A B) = K.map (MonoidHom.fst A B)
        · rw [dif_pos h1eq]
          apply Subtype.ext
          apply Prod.ext
          · exact (subgroup_eq_prod_of_coprime hcop H).symm
          · rw [h1eq]
            exact (subgroup_eq_prod_of_coprime hcop K).symm
        · rw [dif_neg h1eq]
          have hHeq := subgroup_eq_prod_of_coprime hcop H
          have hKeq := subgroup_eq_prod_of_coprime hcop K
          have hprod : IsCycEdge
              ((H.map (MonoidHom.fst A B)).prod (H.map (MonoidHom.snd A B)),
               (K.map (MonoidHom.fst A B)).prod (K.map (MonoidHom.snd A B))) := by
            rwa [← hHeq, ← hKeq]
          have h2eq : H.map (MonoidHom.snd A B) = K.map (MonoidHom.snd A B) := by
            rcases (isCycEdge_prod_iff hcop).mp hprod with ⟨_, _, heq2⟩ | ⟨_, heq1, _⟩
            · exact heq2
            · exact absurd heq1 h1eq
          apply Subtype.ext
          apply Prod.ext
          · exact hHeq.symm
          · rw [h2eq]
            exact hKeq.symm
      right_inv := fun s => by
        rcases s with ⟨⟨⟨H₁, K₁⟩, h1⟩, ⟨H₂, hH₂⟩⟩ | ⟨⟨H₁, hH₁⟩, ⟨⟨H₂, K₂⟩, h2⟩⟩
        · dsimp only
          have hne : (H₁.prod H₂).map (MonoidHom.fst A B) ≠
              (K₁.prod H₂).map (MonoidHom.fst A B) := by
            rw [map_fst_prod, map_fst_prod]
            exact h1.2.2.1.ne
          rw [dif_neg hne]
          apply congrArg Sum.inl
          exact Prod.ext
            (Subtype.ext (Prod.ext (map_fst_prod H₁ H₂) (map_fst_prod K₁ H₂)))
            (Subtype.ext (map_snd_prod H₁ H₂))
        · dsimp only
          have heq : (H₁.prod H₂).map (MonoidHom.fst A B) =
              (H₁.prod K₂).map (MonoidHom.fst A B) := by
            rw [map_fst_prod, map_fst_prod]
          rw [dif_pos heq]
          apply congrArg Sum.inr
          exact Prod.ext
            (Subtype.ext (map_fst_prod H₁ H₂))
            (Subtype.ext (Prod.ext (map_snd_prod H₁ H₂) (map_snd_prod H₁ K₂))) }
  exact Nat.card_congr equiv

/-! ### Module 3: Finite p-groups -/

private lemma exists_zpowers_eq_of_isCyclic {G : Type} [Group G]
    (H : Subgroup G) (hH : IsCyclic H) : ∃ g : G, H = Subgroup.zpowers g := by
  haveI : IsCyclic H := hH
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := H)
  refine ⟨x.1, ?_⟩
  ext y
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · intro hy
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hx ⟨y, hy⟩)
    exact ⟨k, by rw [← Subgroup.coe_zpow x k]; exact congrArg Subtype.val hk⟩
  · rintro ⟨k, rfl⟩
    rw [← Subgroup.coe_zpow x k]
    exact (x ^ k).2

private lemma exists_unique_covBy_of_isPGroup_isCyclic {p : ℕ} (hp : p.Prime)
    {P : Type} [Group P] [Finite P] (hP : IsPGroup p P)
    (H : Subgroup P) (hH : IsCyclic H) (hbot : H ≠ ⊥) :
    ∃! H₁ : Subgroup P, IsCycEdge (H₁, H) := by
  obtain ⟨g, rfl⟩ := exists_zpowers_eq_of_isCyclic H hH
  have hg1 : g ≠ 1 := Subgroup.zpowers_ne_bot.mp hbot
  have hord_dvd : ∃ k, orderOf g ∣ p ^ k := (isPGroup_iff_orderOf_dvd_pow.mp hP) g
  obtain ⟨e, he⟩ := hord_dvd
  obtain ⟨d, _, hord_eq⟩ := (Nat.dvd_prime_pow hp).mp he
  have hord_ne_one : orderOf g ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.mp h)
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_zero : d = 0 := by omega
    rw [hd_zero, pow_zero] at hord_eq
    exact hord_ne_one hord_eq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  let M : Subgroup P := Subgroup.zpowers (g ^ p)
  have hM_cyc : IsCyclic M := inferInstance
  have hM_le : M ≤ Subgroup.zpowers g := Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers g p)
  have hM_ne : M ≠ Subgroup.zpowers g := by
    intro heq
    have hcard_eq : Nat.card M = Nat.card (Subgroup.zpowers g) := congrArg (fun K : Subgroup P => Nat.card K) heq
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow, hord_eq] at hcard_eq
    have hp_dvd : p ∣ p ^ (m + 1) := dvd_pow_self p (Nat.succ_ne_zero m)
    rw [Nat.gcd_eq_right hp_dvd] at hcard_eq
    have hlt := Nat.div_lt_self (pow_pos hp.pos (m + 1)) hp.one_lt
    omega
  have hM_lt : M < Subgroup.zpowers g := lt_of_le_of_ne hM_le hM_ne
  have hmax : ∀ K : Subgroup P, K < Subgroup.zpowers g → K ≤ M := by
    intro K hK x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hK.le hx)
    have hp_dvd_k : (p : ℤ) ∣ k := by
      by_contra hndvd
      have hndvd_nat : ¬ p ∣ k.natAbs := fun h => hndvd (Int.ofNat_dvd_left.mpr h)
      have hcop_pk : Nat.Coprime p k.natAbs := hp.coprime_iff_not_dvd.mpr hndvd_nat
      let Qpow : ℕ := p ^ (m + 1)
      have hcop_pow : Nat.Coprime Qpow k.natAbs := hcop_pk.pow_left (m + 1)
      have hgcd_one : Int.gcd (Qpow : ℤ) k = 1 := by
        rw [Int.gcd_def, Int.natAbs_natCast]
        exact hcop_pow.gcd_eq_one
      let u : ℤ := Int.gcdA (Qpow : ℤ) k
      let v : ℤ := Int.gcdB (Qpow : ℤ) k
      have hbez : (1 : ℤ) = (Qpow : ℤ) * u + k * v := by
        have h := Int.gcd_eq_gcd_ab (Qpow : ℤ) k
        rw [hgcd_one, Nat.cast_one] at h
        exact h
      have hgp : g ^ (Qpow : ℤ) = 1 := by
        rw [zpow_natCast]
        dsimp only [Qpow]
        rw [← hord_eq, pow_orderOf_eq_one]
      have hg_in_K : g ∈ K := by
        have hxpow : (g ^ k) ^ v ∈ K := K.zpow_mem hx v
        have h1 : g = (g ^ k) ^ v := by
          calc
            g = g ^ (1 : ℤ) := (zpow_one g).symm
            _ = g ^ ((Qpow : ℤ) * u + k * v) := by rw [hbez]
            _ = (g ^ (Qpow : ℤ)) ^ u * (g ^ k) ^ v := by rw [zpow_add, zpow_mul, zpow_mul]
            _ = (g ^ k) ^ v := by rw [hgp, one_zpow, one_mul]
        exact h1 ▸ hxpow
      exact (not_le_of_gt hK) (Subgroup.zpowers_le.mpr hg_in_K)
    obtain ⟨t, rfl⟩ := hp_dvd_k
    rw [zpow_mul, zpow_natCast]
    exact Subgroup.zpow_mem_zpowers (g ^ p) t
  refine ⟨M, ⟨hM_cyc, hH, hM_lt, ?_⟩, ?_⟩
  · rintro ⟨K, _, hMK, hKH⟩
    exact (not_le_of_gt hMK) (hmax K hKH)
  · rintro H₁ ⟨hH₁_cyc, _, hH₁_lt, hH₁_no⟩
    have hle : H₁ ≤ M := hmax H₁ hH₁_lt
    by_contra hne
    exact hH₁_no ⟨M, hM_cyc, lt_of_le_of_ne hle hne, hM_lt⟩

private lemma edgeCount_add_one_eq_cycCount_of_isPGroup {p : ℕ} (hp : p.Prime)
    {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) :
    edgeCount P + 1 = cycCount P := by
  classical
  haveI : Finite (Subgroup P) := finite_subgroup P
  rw [edgeCount_eq_natCard, cycCount_eq_natCard]
  let topEdge : {q : Subgroup P × Subgroup P // IsCycEdge q} → {H : Subgroup P // IsCyclic H ∧ H ≠ ⊥} :=
    fun q => ⟨q.1.2, q.2.2.1, fun hbot => by
      have hlt := q.2.2.2.1
      rw [hbot] at hlt
      exact (not_le_of_gt hlt) bot_le⟩
  have hbij : Function.Bijective topEdge := by
    constructor
    · rintro ⟨⟨H₁, H⟩, hq⟩ ⟨⟨H₁', H'⟩, hq'⟩ h
      have hHH : H = H' := congrArg Subtype.val h
      subst hHH
      obtain ⟨M, _, huniq⟩ := exists_unique_covBy_of_isPGroup_isCyclic hp hP H hq.2.1
        (fun hbot => by have hlt := hq.2.2.1; rw [hbot] at hlt; exact (not_le_of_gt hlt) bot_le)
      have h1 : H₁ = M := huniq H₁ hq
      have h2 : H₁' = M := huniq H₁' hq'
      subst h1
      subst h2
      rfl
    · rintro ⟨H, hH, hbot⟩
      obtain ⟨M, hM, _⟩ := exists_unique_covBy_of_isPGroup_isCyclic hp hP H hH hbot
      exact ⟨⟨(M, H), hM⟩, rfl⟩
  have hcard_top :
      Nat.card {q : Subgroup P × Subgroup P // IsCycEdge q} =
        Nat.card {H : Subgroup P // IsCyclic H ∧ H ≠ ⊥} :=
    Nat.card_eq_of_bijective topEdge hbij
  have heq_sum :
      {H : Subgroup P // IsCyclic H} ≃ Unit ⊕ {H : Subgroup P // IsCyclic H ∧ H ≠ ⊥} :=
    { toFun := fun ⟨H, hH⟩ =>
        if h : H = ⊥ then Sum.inl () else Sum.inr ⟨H, hH, h⟩
      invFun := fun s =>
        match s with
        | Sum.inl () => ⟨⊥, inferInstance⟩
        | Sum.inr ⟨H, hH, _⟩ => ⟨H, hH⟩
      left_inv := fun ⟨H, hH⟩ => by
        by_cases h : H = ⊥
        · simp only [dif_pos h]; exact Subtype.ext h.symm
        · simp only [dif_neg h]
      right_inv := fun s => by
        rcases s with ⟨⟩ | ⟨H, hH, h⟩
        · simp only [dif_pos rfl]
        · simp only [dif_neg h] }
  rw [hcard_top, Nat.card_congr heq_sum, Nat.card_sum, Nat.card_unique, add_comm]

private lemma card_cyc_ge_of_isPGroup (p : ℕ) (hp : p.Prime) :
    ∀ (a : ℕ) (P : Type) [Group P] [Finite P],
      IsPGroup p P → Nat.card P = p ^ a → a + 1 ≤ cycCount P
  | 0, P, _, _, hP, hcard => by
    haveI : Finite (Subgroup P) := finite_subgroup P
    rw [cycCount_eq_natCard]
    haveI : Nonempty {H : Subgroup P // IsCyclic H} := ⟨⟨⊥, inferInstance⟩⟩
    exact Nat.card_pos
  | a + 1, P, _, _, hP, hcard => by
    haveI : Fact p.Prime := ⟨hp⟩
    have hdvd : p ^ a ∣ Nat.card P := by
      rw [hcard]
      exact pow_dvd_pow p (Nat.le_succ a)
    obtain ⟨M, hM⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd
    have hPM : IsPGroup p M := hP.to_subgroup M
    have ih := card_cyc_ge_of_isPGroup p hp a M hPM hM
    have hM_ne_top : M ≠ ⊤ := by
      intro htop
      rw [htop, Subgroup.card_top, hcard] at hM
      exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self a)).ne hM.symm
    have hex : ∃ g : P, g ∉ M := by
      by_contra hno
      apply hM_ne_top
      rw [Subgroup.eq_top_iff']
      intro g
      by_contra hg
      exact hno ⟨g, hg⟩
    obtain ⟨g, hg⟩ := hex
    let inj : Unit ⊕ {K : Subgroup M // IsCyclic K} → {H : Subgroup P // IsCyclic H}
      | Sum.inl () => ⟨Subgroup.zpowers g, inferInstance⟩
      | Sum.inr ⟨K, hK⟩ => ⟨K.map M.subtype, by
          haveI : IsCyclic K := hK
          let φ : K →* K.map M.subtype :=
            { toFun := fun x => ⟨M.subtype x.1, Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
              map_one' := Subtype.ext (M.subtype.map_one)
              map_mul' := fun x y => Subtype.ext (M.subtype.map_mul x.1 y.1) }
          apply isCyclic_of_surjective φ
          rintro ⟨y, hy⟩
          obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp hy
          exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
    have hinj : Function.Injective inj := by
      rintro (⟨⟩ | ⟨K₁, hK₁⟩) (⟨⟩ | ⟨K₂, hK₂⟩) heq
      · rfl
      · exfalso
        have hg_mem : g ∈ K₂.map M.subtype := by
          have hval : Subgroup.zpowers g = K₂.map M.subtype := congrArg Subtype.val heq
          rw [← hval]
          exact Subgroup.mem_zpowers g
        exact hg (Subgroup.map_subtype_le K₂ hg_mem)
      · exfalso
        have hg_mem : g ∈ K₁.map M.subtype := by
          have hval : K₁.map M.subtype = Subgroup.zpowers g := congrArg Subtype.val heq
          rw [hval]
          exact Subgroup.mem_zpowers g
        exact hg (Subgroup.map_subtype_le K₁ hg_mem)
      · have hval : K₁.map M.subtype = K₂.map M.subtype := congrArg Subtype.val heq
        apply congrArg Sum.inr
        apply Subtype.ext
        ext x
        constructor
        · intro hx
          have hm : (x : P) ∈ K₂.map M.subtype := by
            rw [← hval]
            exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
          obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hm
          have hy' : y = x := Subtype.ext hyx
          exact hy' ▸ hy
        · intro hx
          have hm : (x : P) ∈ K₁.map M.subtype := by
            rw [hval]
            exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
          obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hm
          have hy' : y = x := Subtype.ext hyx
          exact hy' ▸ hy
    haveI : Finite (Subgroup P) := finite_subgroup P
    haveI : Finite (Subgroup M) := finite_subgroup M
    have hle := Nat.card_le_card_of_injective inj hinj
    rw [Nat.card_sum, Nat.card_unique, ← cycCount_eq_natCard, ← cycCount_eq_natCard] at hle
    omega

private lemma subgroup_eq_of_card_eq_of_isCyclic {Q : Type} [Group Q] [Finite Q] [IsCyclic Q]
    {H₁ H₂ : Subgroup Q} (h : Nat.card H₁ = Nat.card H₂) : H₁ = H₂ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  have htop : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_iff'.mpr hg
  have hord : orderOf g = Nat.card Q := by
    rw [← Nat.card_zpowers, htop, Subgroup.card_top]
  suffices hsub : ∀ H : Subgroup Q, H = Subgroup.zpowers (g ^ (Nat.card Q / Nat.card H)) by
    rw [hsub H₁, hsub H₂, h]
  intro H
  let d : ℕ := Nat.card H
  let N : ℕ := Nat.card Q
  have hd_pos : 0 < d := Nat.card_pos
  have hN_pos : 0 < N := Nat.card_pos
  have hdvd : d ∣ N := Subgroup.card_subgroup_dvd_card H
  let q : ℕ := N / d
  have hqd : q * d = N := Nat.div_mul_cancel hdvd
  have hle : H ≤ Subgroup.zpowers (g ^ q) := by
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    have hpow_d : ((⟨g ^ k, hx⟩ : H) ^ d : H) = 1 := pow_card_eq_one'
    have hpow_q : (g ^ k) ^ d = 1 := by
      rw [← Subgroup.coe_pow ⟨g ^ k, hx⟩ d, hpow_d, Subgroup.coe_one]
    have hzpow : g ^ (k * (d : ℤ)) = 1 := by
      simpa only [zpow_mul, zpow_natCast] using hpow_q
    have hord_dvd : (N : ℤ) ∣ k * (d : ℤ) := by
      rw [← hord]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hzpow
    have hqd_int : (q : ℤ) * (d : ℤ) ∣ k * (d : ℤ) := by
      have hqe : (q : ℤ) * (d : ℤ) = (N : ℤ) := by exact_mod_cast hqd
      rwa [hqe]
    have hqd_k : (q : ℤ) ∣ k :=
      Int.dvd_of_mul_dvd_mul_right (Int.ofNat_ne_zero.mpr hd_pos.ne') hqd_int
    obtain ⟨m, rfl⟩ := hqd_k
    rw [zpow_mul, zpow_natCast]
    exact Subgroup.zpow_mem_zpowers (g ^ q) m
  have hcard_zp : Nat.card (Subgroup.zpowers (g ^ q)) = d := by
    rw [Nat.card_zpowers, orderOf_pow, hord]
    have hq_dvd : q ∣ N := Nat.div_dvd_of_dvd hdvd
    rw [Nat.gcd_eq_right hq_dvd]
    exact Nat.div_div_self hdvd hN_pos.ne'
  have hge : Nat.card (Subgroup.zpowers (g ^ q)) ≤ Nat.card H := le_of_eq hcard_zp
  exact Subgroup.eq_of_le_of_card_ge hle hge

private lemma cycCount_zmod_prime_pow_le {p : ℕ} (hp : p.Prime) (a : ℕ) :
    cycCount (Multiplicative (ZMod (p ^ a))) ≤ a + 1 := by
  let Q := Multiplicative (ZMod (p ^ a))
  have hpa_ne : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
  haveI : NeZero (p ^ a) := ⟨hpa_ne⟩
  have hcardQ : Nat.card Q = p ^ a := card_mult_zmod hpa_ne
  have hexp : ∀ H : Subgroup Q, ∃ k ≤ a, Nat.card H = p ^ k := by
    intro H
    have hdvd : Nat.card H ∣ p ^ a := hcardQ ▸ Subgroup.card_subgroup_dvd_card H
    exact (Nat.dvd_prime_pow hp).mp hdvd
  let f : {H : Subgroup Q // IsCyclic H} → Fin (a + 1) := fun H =>
    ⟨(Nat.card H.1).factorization p, by
      obtain ⟨k, hka, hk⟩ := hexp H.1
      rw [hk, hp.factorization_pow, Finsupp.single_eq_same]
      omega⟩
  have hf_inj : Function.Injective f := by
    intro H₁ H₂ h
    have hval : (Nat.card H₁.1).factorization p = (Nat.card H₂.1).factorization p :=
      congrArg Fin.val h
    obtain ⟨k₁, _, hk₁⟩ := hexp H₁.1
    obtain ⟨k₂, _, hk₂⟩ := hexp H₂.1
    rw [hk₁, hk₂, hp.factorization_pow, hp.factorization_pow,
      Finsupp.single_eq_same, Finsupp.single_eq_same] at hval
    have hcard_eq : Nat.card H₁.1 = Nat.card H₂.1 := by rw [hk₁, hk₂, hval]
    exact Subtype.ext (subgroup_eq_of_card_eq_of_isCyclic hcard_eq)
  rw [cycCount_eq_natCard]
  have hle := Nat.card_le_card_of_injective f hf_inj
  rwa [Nat.card_fin] at hle

private lemma pgroup_le {p : ℕ} (hp : p.Prime) (P : Type) [Group P] [Finite P] (hP : IsPGroup p P) :
    cycCount (Multiplicative (ZMod (Nat.card P))) ≤ cycCount P ∧
    edgeCount (Multiplicative (ZMod (Nat.card P))) ≤ edgeCount P := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := (IsPGroup.iff_card (G := P)).mp hP
  have hpa_ne : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
  haveI : NeZero (p ^ a) := ⟨hpa_ne⟩
  have hcardZ : Nat.card (Multiplicative (ZMod (p ^ a))) = p ^ a := card_mult_zmod hpa_ne
  have hPZ : IsPGroup p (Multiplicative (ZMod (p ^ a))) := IsPGroup.of_card hcardZ
  have hcyc : cycCount (Multiplicative (ZMod (Nat.card P))) ≤ cycCount P := by
    rw [ha]
    exact (cycCount_zmod_prime_pow_le hp a).trans (card_cyc_ge_of_isPGroup p hp a P hP ha)
  have hedgeP := edgeCount_add_one_eq_cycCount_of_isPGroup hp hP
  have hedgeZ := edgeCount_add_one_eq_cycCount_of_isPGroup hp hPZ
  rw [← ha] at hedgeZ
  refine ⟨hcyc, ?_⟩
  omega

/-! ### Module 4: Sylow product decomposition for finite nilpotent groups -/

private noncomputable def sylowSubgroup {G : Type} [Group G] [Finite G] (p : ℕ) : Subgroup G :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    ((default : Sylow p G) : Subgroup G)
  else
    ⊥

private def piInsertEquiv {G : Type} [Group G] (F : ℕ → Subgroup G) {p : ℕ} {s : Finset ℕ}
    (hp : p ∉ s) :
    (∀ q : (insert p s : Finset ℕ), F q.1) ≃* F p × (∀ q : s, F q.1) where
  toFun f := (f ⟨p, Finset.mem_insert_self p s⟩, fun q => f ⟨q.1, Finset.mem_insert_of_mem q.2⟩)
  invFun af q :=
    if h : q.1 = p then
      h.symm ▸ af.1
    else
      af.2 ⟨q.1, Or.elim (Finset.mem_insert.mp q.2) (fun h' => absurd h' h) id⟩
  left_inv f := by
    funext ⟨k, hk⟩
    by_cases h : k = p
    · subst h
      simp only [dif_pos rfl]
    · simp only [dif_neg h]
  right_inv af := by
    rcases af with ⟨a, f⟩
    apply Prod.ext
    · dsimp only
      rw [dif_pos rfl]
    · funext ⟨k, hk⟩
      have hne : k ≠ p := fun he => hp (he ▸ hk)
      simp only [dif_neg hne]
  map_mul' f g := by
    apply Prod.ext <;> rfl

private lemma coprime_card_pi {G : Type} [Group G] [Finite G] (F : ℕ → Subgroup G) (p : ℕ)
    (hp : p.Prime) (hP : IsPGroup p (F p)) :
    ∀ s : Finset ℕ, p ∉ s → (∀ q ∈ s, q.Prime) → (∀ q ∈ s, IsPGroup q (F q)) →
      (Nat.card (F p)).Coprime (Nat.card (∀ q : s, F q.1)) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ _
    have hcard_empty : Nat.card (∀ q : (∅ : Finset ℕ), F q.1) = 1 := by
      haveI : Unique (∀ q : (∅ : Finset ℕ), F q.1) :=
        ⟨⟨fun q => absurd q.2 (Finset.notMem_empty q.1)⟩,
         fun f => funext fun q => absurd q.2 (Finset.notMem_empty q.1)⟩
      exact Nat.card_unique
    rw [hcard_empty]
    exact Nat.coprime_one_right _
  | @insert r s hr_not ih =>
    intro hp_not hs_prime hs_pgroup
    have hr_prime : r.Prime := hs_prime r (Finset.mem_insert_self r s)
    have hp_not_s : p ∉ s := fun h => hp_not (Finset.mem_insert_of_mem h)
    have hp_ne_r : p ≠ r := fun he => hp_not (he ▸ Finset.mem_insert_self r s)
    have hcop_pr : (Nat.card (F p)).Coprime (Nat.card (F r)) := by
      haveI : Fact p.Prime := ⟨hp⟩
      haveI : Fact r.Prime := ⟨hr_prime⟩
      exact IsPGroup.coprime_card_of_ne p r hp_ne_r (F p) (F r) hP
        (hs_pgroup r (Finset.mem_insert_self r s))
    have hcop_ps : (Nat.card (F p)).Coprime (Nat.card (∀ q : s, F q.1)) :=
      ih hp_not_s (fun q hq => hs_prime q (Finset.mem_insert_of_mem hq))
        (fun q hq => hs_pgroup q (Finset.mem_insert_of_mem hq))
    rw [Nat.card_congr (piInsertEquiv F hr_not).toEquiv, Nat.card_prod]
    exact hcop_pr.mul_right hcop_ps

private lemma nilpotent_pi_le {G : Type} [Group G] [Finite G] (F : ℕ → Subgroup G) :
    ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) → (∀ q ∈ s, IsPGroup q (F q)) →
      cycCount (Multiplicative (ZMod (Nat.card (∀ q : s, F q.1)))) ≤ cycCount (∀ q : s, F q.1) ∧
      edgeCount (Multiplicative (ZMod (Nat.card (∀ q : s, F q.1)))) ≤ edgeCount (∀ q : s, F q.1) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    haveI : Unique (∀ q : (∅ : Finset ℕ), F q.1) :=
      ⟨⟨fun q => absurd q.2 (Finset.notMem_empty q.1)⟩,
       fun f => funext fun q => absurd q.2 (Finset.notMem_empty q.1)⟩
    have hcard_empty : Nat.card (∀ q : (∅ : Finset ℕ), F q.1) = 1 := Nat.card_unique
    rw [hcard_empty]
    haveI : NeZero 1 := ⟨one_ne_zero⟩
    have hcardZ1 : Nat.card (Multiplicative (ZMod 1)) = 1 := card_mult_zmod one_ne_zero
    haveI : Subsingleton (Multiplicative (ZMod 1)) :=
      Finite.card_le_one_iff_subsingleton.mp (le_of_eq hcardZ1)
    let e0 : Multiplicative (ZMod 1) ≃* ∀ q : (∅ : Finset ℕ), F q.1 :=
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _ }
    exact ⟨le_of_eq (cycCount_of_mulEquiv e0), le_of_eq (edgeCount_of_mulEquiv e0)⟩
  | @insert p s hp_not ih =>
    intro hs_prime hs_pgroup
    have hp_prime : p.Prime := hs_prime p (Finset.mem_insert_self p s)
    have hPp : IsPGroup p (F p) := hs_pgroup p (Finset.mem_insert_self p s)
    have ih' := ih (fun q hq => hs_prime q (Finset.mem_insert_of_mem hq))
      (fun q hq => hs_pgroup q (Finset.mem_insert_of_mem hq))
    let eProd := piInsertEquiv F hp_not
    have hcard_prod :
        Nat.card (∀ q : (insert p s : Finset ℕ), F q.1) =
          Nat.card (F p) * Nat.card (∀ q : s, F q.1) := by
      rw [Nat.card_congr eProd.toEquiv, Nat.card_prod]
    have hcop : (Nat.card (F p)).Coprime (Nat.card (∀ q : s, F q.1)) :=
      coprime_card_pi F p hp_prime hPp s hp_not
        (fun q hq => hs_prime q (Finset.mem_insert_of_mem hq))
        (fun q hq => hs_pgroup q (Finset.mem_insert_of_mem hq))
    have hpg := pgroup_le hp_prime (F p) hPp
    let m : ℕ := Nat.card (F p)
    let n : ℕ := Nat.card (∀ q : s, F q.1)
    have hm_ne : m ≠ 0 := Nat.card_pos.ne'
    have hn_ne : n ≠ 0 := Nat.card_pos.ne'
    haveI : NeZero m := ⟨hm_ne⟩
    haveI : NeZero n := ⟨hn_ne⟩
    have hcopZ :
        (Nat.card (Multiplicative (ZMod m))).Coprime (Nat.card (Multiplicative (ZMod n))) := by
      rwa [card_mult_zmod hm_ne, card_mult_zmod hn_ne]
    let eZ := multZModChineseRemainder hcop
    rw [hcard_prod]
    have hcyc_lhs :
        cycCount (Multiplicative (ZMod (m * n))) =
          cycCount (Multiplicative (ZMod m)) * cycCount (Multiplicative (ZMod n)) := by
      rw [cycCount_of_mulEquiv eZ]
      exact cycCount_prod_of_coprime hcopZ
    have hcyc_rhs :
        cycCount (∀ q : (insert p s : Finset ℕ), F q.1) =
          cycCount (F p) * cycCount (∀ q : s, F q.1) := by
      rw [cycCount_of_mulEquiv eProd]
      exact cycCount_prod_of_coprime hcop
    have hedge_lhs :
        edgeCount (Multiplicative (ZMod (m * n))) =
          edgeCount (Multiplicative (ZMod m)) * cycCount (Multiplicative (ZMod n)) +
          cycCount (Multiplicative (ZMod m)) * edgeCount (Multiplicative (ZMod n)) := by
      rw [edgeCount_of_mulEquiv eZ]
      exact edgeCount_prod_of_coprime hcopZ
    have hedge_rhs :
        edgeCount (∀ q : (insert p s : Finset ℕ), F q.1) =
          edgeCount (F p) * cycCount (∀ q : s, F q.1) +
          cycCount (F p) * edgeCount (∀ q : s, F q.1) := by
      rw [edgeCount_of_mulEquiv eProd]
      exact edgeCount_prod_of_coprime hcop
    refine ⟨?_, ?_⟩
    · rw [hcyc_lhs, hcyc_rhs]
      exact Nat.mul_le_mul hpg.1 ih'.1
    · rw [hedge_lhs, hedge_rhs]
      exact Nat.add_le_add (Nat.mul_le_mul hpg.2 ih'.1) (Nat.mul_le_mul hpg.1 ih'.2)

private noncomputable def sylowPiEquiv (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] :
    (∀ p : (Nat.card G).primeFactors, sylowSubgroup (G := G) p.1) ≃* G := by
  let e1 : (∀ p : (Nat.card G).primeFactors, sylowSubgroup (G := G) p.1) ≃*
      (∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p.1 G, P) := by
    apply MulEquiv.piCongrRight
    rintro ⟨p, hp⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    haveI : Fact p.Prime := ⟨hp_prime⟩
    haveI : Finite (Subgroup G) := finite_subgroup G
    haveI : Finite (Sylow p G) :=
      Finite.of_injective (fun P : Sylow p G => (P : Subgroup G)) (fun _ _ h => Sylow.ext h)
    have hsub : sylowSubgroup (G := G) p = ((default : Sylow p G) : Subgroup G) := by
      simp only [sylowSubgroup, dif_pos hp_prime]
    have huniq : ∀ P : Sylow p G, P = (default : Sylow p G) :=
      (Sylow.unique_of_normal (default : Sylow p G) inferInstance).uniq
    let esub : sylowSubgroup (G := G) p ≃* ((default : Sylow p G) : Subgroup G) :=
      MulEquiv.subgroupCongr hsub
    let epi : ((default : Sylow p G) : Subgroup G) ≃* (∀ P : Sylow p G, P) :=
      { toFun := fun x P =>
          ⟨x.1, by
            rw [huniq P]
            exact x.2⟩
        invFun := fun f => ⟨(f default).1, (f default).2⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun f => by
          funext P
          have heq : P = (default : Sylow p G) := huniq P
          subst heq
          apply Subtype.ext
          rfl
        map_mul' := fun x y => by
          funext P
          apply Subtype.ext
          rfl }
    exact esub.trans epi
  exact e1.trans (Sylow.directProductOfNormal (fun {_ _} P => inferInstance))

theorem OMA.solution : OMA.R_arxiv_2302_05784_R1.H1 := by
  intro G _ _ hnil _
  haveI : Group.IsNilpotent G := hnil
  let e := sylowPiEquiv G
  have hpi := nilpotent_pi_le (sylowSubgroup (G := G)) (Nat.card G).primeFactors
    (fun q hq => Nat.prime_of_mem_primeFactors hq)
    (fun q hq => by
      have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
      haveI : Fact q.Prime := ⟨hq'⟩
      have hsub : sylowSubgroup (G := G) q = ((default : Sylow q G) : Subgroup G) := by
        simp only [sylowSubgroup, dif_pos hq']
      rw [hsub]
      exact (default : Sylow q G).isPGroup')
  have hcard : Nat.card (∀ p : (Nat.card G).primeFactors, sylowSubgroup (G := G) p.1) = Nat.card G :=
    Nat.card_congr e.toEquiv
  have hedge := hpi.2
  rw [hcard, edgeCount_of_mulEquiv e] at hedge
  exact hedge
