import OMAStatements.S_mo_261940

namespace OMA.P_mo_261940

open Subgroup OMA.S_mo_261940

/-! ### Section 1: Monotonicity of `wielandtStep` and `|Aut G| ≤ |G|^(log₂ |G|)` -/

lemma wielandtStep_mono {a b : ℕ} (h : a ≤ b) : wielandtStep a ≤ wielandtStep b := by
  unfold wielandtStep
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have hlog : Nat.log 2 a ≤ Nat.log 2 b := Nat.log_mono_right h
    calc a ^ (1 + Nat.log 2 a)
        ≤ b ^ (1 + Nat.log 2 a) := Nat.pow_le_pow_left h _
      _ ≤ b ^ (1 + Nat.log 2 b) := Nat.pow_le_pow_right (ha.trans_le h) (by omega)

lemma exists_finset_closure_eq_top_card_le_log (G : Type*) [Group G] [Finite G] :
    ∃ s : Finset G, Subgroup.closure (s : Set G) = ⊤ ∧ s.card ≤ Nat.log 2 (Nat.card G) := by
  classical
  have step : ∀ k (s : Finset G),
      Nat.card G - Nat.card (Subgroup.closure (s : Set G)) ≤ k →
      2 ^ s.card ≤ Nat.card (Subgroup.closure (s : Set G)) →
      ∃ t : Finset G, Subgroup.closure (t : Set G) = ⊤ ∧ 2 ^ t.card ≤ Nat.card G := by
    intro k
    induction k with
    | zero =>
      intro s hk hpow
      have hle : Nat.card (Subgroup.closure (s : Set G)) ≤ Nat.card G :=
        Subgroup.card_le_card_group _
      have heq : Nat.card (Subgroup.closure (s : Set G)) = Nat.card G := by omega
      have htop : Subgroup.closure (s : Set G) = ⊤ := by
        rw [← Subgroup.index_eq_one]
        have hmul := Subgroup.card_mul_index (Subgroup.closure (s : Set G))
        have hpos : 0 < Nat.card G := Nat.card_pos
        rw [heq] at hmul
        nlinarith
      exact ⟨s, htop, hpow.trans hle⟩
    | succ k ih =>
      intro s hk hpow
      by_cases htop : Subgroup.closure (s : Set G) = ⊤
      · exact ⟨s, htop, hpow.trans (Subgroup.card_le_card_group _)⟩
      · have hne : ∃ g : G, g ∉ Subgroup.closure (s : Set G) := by
          by_contra h
          push Not at h
          exact htop (eq_top_iff.mpr fun g _ => h g)
        obtain ⟨g, hg⟩ := hne
        have hgs : g ∉ s := fun h => hg (Subgroup.subset_closure h)
        set S := Subgroup.closure (s : Set G)
        set S' := Subgroup.closure ((insert g s : Finset G) : Set G)
        have hSS' : S < S' := by
          refine lt_of_le_of_ne (Subgroup.closure_mono (by simp)) ?_
          intro heq
          exact hg (heq ▸ Subgroup.subset_closure (by simp))
        have hdvd : Nat.card S ∣ Nat.card S' :=
          Subgroup.card_dvd_of_le hSS'.le
        have hlt : Nat.card S < Nat.card S' := by
          have hle : Nat.card S ≤ Nat.card S' := Nat.le_of_dvd Nat.card_pos hdvd
          refine lt_of_le_of_ne hle ?_
          intro heq
          have : Fintype S := Fintype.ofFinite S
          have : Fintype S' := Fintype.ofFinite S'
          have hinj : Function.Injective (Subgroup.inclusion hSS'.le) :=
            Subgroup.inclusion_injective hSS'.le
          have hcard : Fintype.card S = Fintype.card S' := by
            simpa only [Nat.card_eq_fintype_card] using heq
          have hsurj := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩ |>.2
          obtain ⟨⟨x, hx⟩, hgx⟩ := hsurj ⟨g, Subgroup.subset_closure (by simp)⟩
          have : x = g := congrArg Subtype.val hgx
          exact hg (this ▸ hx)
        obtain ⟨m, hm⟩ := hdvd
        have hm2 : 2 ≤ m := by
          have hpos : 0 < Nat.card S := Nat.card_pos
          rcases m with _ | _ | m
          · simp at hm; omega
          · simp at hm; omega
          · omega
        have hdouble : 2 * Nat.card S ≤ Nat.card S' := by nlinarith
        have hpow' : 2 ^ (insert g s).card ≤ Nat.card S' := by
          rw [Finset.card_insert_of_notMem hgs, pow_succ']
          exact (Nat.mul_le_mul_left 2 hpow).trans hdouble
        have hk' : Nat.card G - Nat.card S' ≤ k := by omega
        exact ih (insert g s) hk' hpow'
  obtain ⟨s, htop, hpow⟩ := step (Nat.card G) ∅ (Nat.sub_le _ _) (by simp)
  exact ⟨s, htop, Nat.le_log_of_pow_le (by omega) hpow⟩

lemma card_mulAut_le (G : Type*) [Group G] [Finite G] :
    Nat.card (MulAut G) ≤ (Nat.card G) ^ (Nat.log 2 (Nat.card G)) := by
  obtain ⟨s, htop, hs⟩ := exists_finset_closure_eq_top_card_le_log G
  have hinj : Function.Injective (fun (e : MulAut G) (x : s) => e x.1) := by
    intro e₁ e₂ h
    ext g
    have hg : g ∈ Subgroup.closure (s : Set G) := htop ▸ trivial
    refine Subgroup.closure_induction (fun x hx => ?_) (by simp)
      (fun x y _ _ hx hy => by simp [hx, hy]) (fun x _ hx => by simp [hx]) hg
    exact congrFun h ⟨x, hx⟩
  have h1 : Nat.card (MulAut G) ≤ Nat.card (s → G) := Nat.card_le_card_of_injective _ hinj
  have h2 : Nat.card (s → G) = (Nat.card G) ^ s.card := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := s), Fintype.card_coe]
  rw [h2] at h1
  exact h1.trans (Nat.pow_le_pow_right Nat.card_pos hs)

lemma card_le_wielandtStep_of_le_normalizer {G : Type*} [Group G] [Finite G]
    (L M : Subgroup G) (hLM : L ≤ Subgroup.normalizer (M : Set G))
    (hC : Subgroup.centralizer (M : Set G) ⊓ L ≤ M) :
    Nat.card L ≤ wielandtStep (Nat.card M) := by
  let φ : L →* MulAut M :=
    { toFun := fun l =>
        { toFun := fun m => ⟨l.1 * m.1 * l.1⁻¹, (hLM l.2 m.1).mp m.2⟩
          invFun := fun m => ⟨l.1⁻¹ * m.1 * l.1, by
            have := (hLM (L.inv_mem l.2) m.1).mp m.2
            simpa using this⟩
          left_inv := fun m => by ext; change l.1⁻¹ * (l.1 * m.1 * l.1⁻¹) * l.1 = m.1; group
          right_inv := fun m => by ext; change l.1 * (l.1⁻¹ * m.1 * l.1) * l.1⁻¹ = m.1; group
          map_mul' := fun m₁ m₂ => by
            ext; change l.1 * (m₁.1 * m₂.1) * l.1⁻¹ = (l.1 * m₁.1 * l.1⁻¹) * (l.1 * m₂.1 * l.1⁻¹)
            group }
      map_one' := by ext m; simp
      map_mul' := fun l₁ l₂ => by ext m; simp [mul_assoc] }
  have hker : ∀ l : L, l ∈ φ.ker → l.1 ∈ M := by
    intro l hl
    apply hC
    refine ⟨?_, l.2⟩
    intro m hm
    have h1 := congrArg Subtype.val (MulEquiv.congr_fun hl ⟨m, hm⟩)
    simp [φ] at h1
    exact (eq_mul_of_mul_inv_eq h1).symm
  have hker_card : Nat.card φ.ker ≤ Nat.card M := by
    refine Nat.card_le_card_of_injective (fun x : φ.ker => (⟨x.1.1, hker x.1 x.2⟩ : M)) ?_
    intro x y h
    have hval : x.1.1 = y.1.1 := by simpa only [Subtype.mk.injEq] using h
    exact Subtype.ext (Subtype.ext hval)
  have hrange_card : Nat.card φ.range ≤ Nat.card (MulAut M) :=
    Subgroup.card_le_card_group φ.range
  have hmul : Nat.card L = Nat.card φ.range * Nat.card φ.ker := by
    have h1 := Subgroup.card_mul_index φ.ker
    have h2 : φ.ker.index = Nat.card (L ⧸ φ.ker) := rfl
    have h3 : Nat.card (L ⧸ φ.ker) = Nat.card φ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [h2, h3] at h1
    linarith [h1]
  rw [hmul, mul_comm, wielandtStep, pow_add, pow_one]
  exact Nat.mul_le_mul hker_card (hrange_card.trans (card_mulAut_le M))

/-! ### Section 2: Lower bound via `A_5^n ⋊ S_n` -/

abbrev A5 := alternatingGroup (Fin 5)

lemma card_A5 : Nat.card A5 = 60 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma center_A5_eq_bot : Subgroup.center A5 = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  have h1 : ∀ b : A5, b * a = a * b := fun b => (Subgroup.mem_center_iff.mp ha) b
  have h2 : ∀ x : A5, (∀ b : A5, b * x = x * b) → x = 1 := by decide
  exact h2 a h1

lemma exists_ne_one_A5 : ∃ x : A5, x ≠ 1 := by
  decide

lemma lower_bound (n : ℕ) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
      H.IsSubnormal ∧ Subgroup.centralizer (H : Set G) = ⊥ ∧
      Nat.card H = 60 ^ n ∧ Nat.card G = 60 ^ n * n.factorial := by
  let φ : Equiv.Perm (Fin n) →* MulAut (Fin n → A5) :=
    { toFun := fun σ =>
        { toFun := fun f i => f (σ⁻¹ i)
          invFun := fun f i => f (σ i)
          left_inv := fun f => by ext i; simp
          right_inv := fun f => by ext i; simp
          map_mul' := fun f g => by ext i; rfl }
      map_one' := by ext f i; rfl
      map_mul' := fun σ τ => by ext f i; simp }
  let G : Type := (Fin n → A5) ⋊[φ] Equiv.Perm (Fin n)
  let eG : G ≃ (Fin n → A5) × Equiv.Perm (Fin n) :=
    { toFun := fun g => (g.left, g.right)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hFinG : Finite G := Finite.of_equiv _ eG.symm
  let H : Subgroup G := SemidirectProduct.inl.range
  have hH_norm : H.Normal := by
    have hker : H = SemidirectProduct.rightHom.ker := by
      ext ⟨f, σ⟩
      simp only [H, MonoidHom.mem_range, MonoidHom.mem_ker]
      change (∃ x, (⟨x, 1⟩ : G) = ⟨f, σ⟩) ↔ σ = 1
      constructor
      · rintro ⟨x, hx⟩
        exact (congrArg SemidirectProduct.right hx).symm
      · intro hσ
        exact ⟨f, by subst hσ; rfl⟩
    rw [hker]
    exact MonoidHom.normal_ker _
  refine ⟨G, inferInstance, hFinG, H, hH_norm.isSubnormal, ?_, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro g hmem
    rcases g with ⟨a, σ⟩
    have hcomm : ∀ f : Fin n → A5,
        (⟨a, σ⟩ : G) * ⟨f, 1⟩ = ⟨f, 1⟩ * ⟨a, σ⟩ := by
      intro f
      exact (hmem (SemidirectProduct.inl f) ⟨f, rfl⟩).symm
    have hσ : σ = 1 := by
      ext i
      by_contra hne
      have hne' : σ⁻¹ i ≠ i := by
        intro h
        apply hne
        have := congrArg (fun j => (σ j : ℕ)) h
        simpa using this.symm
      obtain ⟨x, hx⟩ := exists_ne_one_A5
      let f : Fin n → A5 := fun j => if j = i then x else 1
      have h1 := congrArg (fun g : G => g.left i) (hcomm f)
      change a i * f (σ⁻¹ i) = f i * a i at h1
      simp only [f, if_neg hne', ite_true, mul_one] at h1
      have h3 : x = 1 := by
        have := congrArg (· * (a i)⁻¹) h1
        simpa [mul_assoc] using this.symm
      exact hx h3
    subst hσ
    have ha : a = 1 := by
      funext i
      have ha_center : a i ∈ Subgroup.center A5 := by
        rw [Subgroup.mem_center_iff]
        intro b
        have h1 := congrArg (fun g : G => g.left i) (hcomm (fun _ => b))
        change a i * b = b * a i at h1
        exact h1.symm
      rw [center_A5_eq_bot, Subgroup.mem_bot] at ha_center
      exact ha_center
    subst ha
    rfl
  · have hinj : Function.Injective (SemidirectProduct.inl : (Fin n → A5) →* G) :=
      SemidirectProduct.inl_injective
    let eH : (Fin n → A5) ≃ H :=
      Equiv.ofBijective (fun f => ⟨SemidirectProduct.inl f, ⟨f, rfl⟩⟩)
        ⟨fun f g h => hinj (congrArg Subtype.val h), fun ⟨_, f, hf⟩ => ⟨f, Subtype.ext hf⟩⟩
    rw [← Nat.card_congr eH, Nat.card_fun, card_A5, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [Nat.card_congr eG, Nat.card_prod, Nat.card_fun, card_A5,
      Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
      Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)), Fintype.card_perm, Fintype.card_fin]

/-! ### Section 3: Nilpotent residual and Fitting's theorem -/

lemma mem_sup_of_normal_right {G : Type*} [Group G] {A N : Subgroup G} [N.Normal]
    {x : G} (hx : x ∈ A ⊔ N) : ∃ a ∈ A, ∃ n ∈ N, a * n = x := by
  rw [Subgroup.sup_eq_closure] at hx
  refine Subgroup.closure_induction ?_ (⟨1, A.one_mem, 1, N.one_mem, one_mul 1⟩) ?_ ?_ hx
  · rintro y (hyA | hyN)
    · exact ⟨y, hyA, 1, N.one_mem, mul_one y⟩
    · exact ⟨1, A.one_mem, y, hyN, one_mul y⟩
  · rintro _ _ _ _ ⟨a₁, ha₁, n₁, hn₁, rfl⟩ ⟨a₂, ha₂, n₂, hn₂, rfl⟩
    refine ⟨a₁ * a₂, A.mul_mem ha₁ ha₂, (a₂⁻¹ * n₁ * a₂) * n₂,
      N.mul_mem (by simpa using ‹N.Normal›.conj_mem n₁ hn₁ a₂⁻¹) hn₂, ?_⟩
    group
  · rintro _ _ ⟨a, ha, n, hn, rfl⟩
    refine ⟨a⁻¹, A.inv_mem ha, a * n⁻¹ * a⁻¹, ‹N.Normal›.conj_mem n⁻¹ (N.inv_mem hn) a, ?_⟩
    group

lemma card_sup_mul_card_inf {G : Type*} [Group G] [Finite G]
    (A B : Subgroup G) [A.Normal] :
    Nat.card (A ⊔ B : Subgroup G) * Nat.card (A ⊓ B : Subgroup G) = Nat.card A * Nat.card B := by
  have h := Subgroup.card_mul_index (A.subgroupOf (B ⊔ A))
  have h1 : Nat.card (A.subgroupOf (B ⊔ A)) = Nat.card A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
  have h2 : (A.subgroupOf (B ⊔ A)).index = Nat.card ((B ⊔ A : Subgroup G) ⧸ A.subgroupOf (B ⊔ A)) := rfl
  have h3 : Nat.card ((B ⊔ A : Subgroup G) ⧸ A.subgroupOf (B ⊔ A)) =
      Nat.card (B ⧸ A.subgroupOf B) :=
    Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient B A).symm.toEquiv
  have h4 := Subgroup.card_mul_index (A.subgroupOf B)
  let eInf : (A.subgroupOf B) ≃ (A ⊓ B : Subgroup G) :=
    { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h5 : Nat.card (A.subgroupOf B) = Nat.card (A ⊓ B : Subgroup G) := Nat.card_congr eInf
  rw [h1, h2, h3] at h
  have h6 : (A.subgroupOf B).index = Nat.card (B ⧸ A.subgroupOf B) := rfl
  rw [h5, h6] at h4
  rw [sup_comm]
  calc Nat.card (B ⊔ A : Subgroup G) * Nat.card (A ⊓ B : Subgroup G)
      = Nat.card A * Nat.card (B ⧸ A.subgroupOf B) * Nat.card (A ⊓ B : Subgroup G) := by rw [← h]
    _ = Nat.card A * (Nat.card (A ⊓ B : Subgroup G) * Nat.card (B ⧸ A.subgroupOf B)) := by ring
    _ = Nat.card A * Nat.card B := by rw [h4]

lemma isPGroup_sup_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (A B : Subgroup G) [A.Normal] (hA : IsPGroup p A) (hB : IsPGroup p B) :
    IsPGroup p (A ⊔ B : Subgroup G) := by
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hA
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hB
  refine IsPGroup.of_card_dvd_pow (n := a + b) ?_
  have hmul := card_sup_mul_card_inf A B
  rw [ha, hb, ← pow_add] at hmul
  exact ⟨Nat.card (A ⊓ B : Subgroup G), hmul.symm⟩

lemma sylow_subsingleton_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) [P.Normal] : Subsingleton (Sylow p G) := by
  refine ⟨fun Q₁ Q₂ => ?_⟩
  have h1 : Q₁ = P := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q₁
    rw [← hg, Sylow.smul_eq_of_normal]
  have h2 : Q₂ = P := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q₂
    rw [← hg, Sylow.smul_eq_of_normal]
  exact h1.trans h2.symm

lemma normal_map_sylow_of_normal_nilpotent {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (A : Subgroup G) [A.Normal] [Group.IsNilpotent A] (PA : Sylow p A) :
    (PA.toSubgroup.map A.subtype).Normal := by
  have : Subsingleton (Sylow p A) := sylow_subsingleton_of_normal PA
  have hchar : PA.toSubgroup.Characteristic := Sylow.characteristic_of_subsingleton PA
  constructor
  intro n hn g
  obtain ⟨a, ha, rfl⟩ := hn
  have hconj : g * a.1 * g⁻¹ ∈ A := ‹A.Normal›.conj_mem a.1 a.2 g
  refine ⟨⟨g * a.1 * g⁻¹, hconj⟩, ?_, rfl⟩
  let e : A ≃* A :=
    { toFun := fun x => ⟨g * x.1 * g⁻¹, ‹A.Normal›.conj_mem x.1 x.2 g⟩
      invFun := fun x => ⟨g⁻¹ * x.1 * g, by
        have := ‹A.Normal›.conj_mem x.1 x.2 g⁻¹
        simpa using this⟩
      left_inv := fun x => by ext; change g⁻¹ * (g * x.1 * g⁻¹) * g = x.1; group
      right_inv := fun x => by ext; change g * (g⁻¹ * x.1 * g) * g⁻¹ = x.1; group
      map_mul' := fun x y => by
        ext; change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group }
  have hmap := (Subgroup.characteristic_iff_map_eq.mp hchar) e
  rw [← hmap]
  exact ⟨a, ha, rfl⟩

lemma isNilpotent_sup_of_normal {G : Type*} [Group G] [Finite G]
    (A B : Subgroup G) [A.Normal] [B.Normal] [Group.IsNilpotent A] [Group.IsNilpotent B]
    (hAB : A ⊔ B = ⊤) : Group.IsNilpotent G := by
  refine (Group.isNilpotent_of_finite_tfae.out 0 3 rfl rfl).mpr ?_
  intro p hp P
  let PA : Sylow p A := Classical.arbitrary _
  let PB : Sylow p B := Classical.arbitrary _
  let PA' : Subgroup G := PA.toSubgroup.map A.subtype
  let PB' : Subgroup G := PB.toSubgroup.map B.subtype
  have hPA'_norm : PA'.Normal := normal_map_sylow_of_normal_nilpotent A PA
  have hPB'_norm : PB'.Normal := normal_map_sylow_of_normal_nilpotent B PB
  have hPA'_p : IsPGroup p PA' := PA.isPGroup'.map A.subtype
  have hPB'_p : IsPGroup p PB' := PB.isPGroup'.map B.subtype
  let Q : Subgroup G := PA' ⊔ PB'
  have hQ_norm : Q.Normal := Subgroup.sup_normal PA' PB'
  have hQ_p : IsPGroup p Q := isPGroup_sup_of_normal PA' PB' hPA'_p hPB'_p
  obtain ⟨P', hQP'⟩ := hQ_p.exists_le_sylow
  have hcard_PA' : Nat.card PA' = Nat.card PA := by
    refine (Nat.card_congr (Equiv.ofBijective (fun x : PA => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : PA'))
      ⟨fun x y h => by
        rcases x with ⟨⟨x, hxA⟩, hxP⟩; rcases y with ⟨⟨y, hyA⟩, hyP⟩
        have hxy : x = y := by injection h
        subst hxy; rfl,
       fun ⟨_, a, ha, h⟩ => ⟨⟨a, ha⟩, Subtype.ext h⟩⟩)).symm
  have hcard_PB' : Nat.card PB' = Nat.card PB := by
    refine (Nat.card_congr (Equiv.ofBijective (fun x : PB => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : PB'))
      ⟨fun x y h => by
        rcases x with ⟨⟨x, hxB⟩, hxP⟩; rcases y with ⟨⟨y, hyB⟩, hyP⟩
        have hxy : x = y := by injection h
        subst hxy; rfl,
       fun ⟨_, b, hb, h⟩ => ⟨⟨b, hb⟩, Subtype.ext h⟩⟩)).symm
  have hQ_card_ge : Nat.card P' ≤ Nat.card Q := by
    have h1 := card_sup_mul_card_inf A B
    rw [hAB, Subgroup.card_top] at h1
    have h2 := card_sup_mul_card_inf PA' PB'
    have hle_inf : PA' ⊓ PB' ≤ A ⊓ B := by
      intro x ⟨hxA, hxB⟩
      obtain ⟨a, _, rfl⟩ := hxA
      obtain ⟨b, _, hb⟩ := hxB
      exact ⟨a.2, hb ▸ b.2⟩
    have hdvd_inf : Nat.card (PA' ⊓ PB' : Subgroup G) ∣ Nat.card (A ⊓ B : Subgroup G) :=
      Subgroup.card_dvd_of_le hle_inf
    have hv_inf : (Nat.card (PA' ⊓ PB' : Subgroup G)).factorization p ≤
        (Nat.card (A ⊓ B : Subgroup G)).factorization p :=
      (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr hdvd_inf p
    have hv1 : (Nat.card G).factorization p + (Nat.card (A ⊓ B : Subgroup G)).factorization p =
        (Nat.card A).factorization p + (Nat.card B).factorization p := by
      have := congrArg (fun n => n.factorization p) h1
      rwa [Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
           Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
           Finsupp.add_apply, Finsupp.add_apply] at this
    have hv2 : (Nat.card Q).factorization p + (Nat.card (PA' ⊓ PB' : Subgroup G)).factorization p =
        (Nat.card PA').factorization p + (Nat.card PB').factorization p := by
      have := congrArg (fun n => n.factorization p) h2
      rwa [Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
           Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
           Finsupp.add_apply, Finsupp.add_apply] at this
    have hvPA : (Nat.card PA').factorization p = (Nat.card A).factorization p := by
      rw [hcard_PA', PA.card_eq_multiplicity, Nat.Prime.factorization_pow hp.out,
        Finsupp.single_eq_same, Nat.factorization_def _ hp.out]
    have hvPB : (Nat.card PB').factorization p = (Nat.card B).factorization p := by
      rw [hcard_PB', PB.card_eq_multiplicity, Nat.Prime.factorization_pow hp.out,
        Finsupp.single_eq_same, Nat.factorization_def _ hp.out]
    have hvQ_ge : (Nat.card G).factorization p ≤ (Nat.card Q).factorization p := by omega
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQ_p
    have hk_eq : k = (Nat.card Q).factorization p := by
      rw [hk, Nat.Prime.factorization_pow hp.out, Finsupp.single_eq_same]
    rw [P'.card_eq_multiplicity, hk, hk_eq]
    exact Nat.pow_le_pow_right hp.out.pos hvQ_ge
  have hQP'_eq : Q = P'.toSubgroup := by
    have hdvd : Nat.card Q ∣ Nat.card P' := Subgroup.card_dvd_of_le hQP'
    have hcard_eq : Nat.card Q = Nat.card P' := le_antisymm (Nat.le_of_dvd Nat.card_pos hdvd) hQ_card_ge
    have : Fintype Q := Fintype.ofFinite Q
    have : Fintype P'.toSubgroup := Fintype.ofFinite P'.toSubgroup
    have hinj : Function.Injective (Subgroup.inclusion hQP') := Subgroup.inclusion_injective hQP'
    have hfc : Fintype.card Q = Fintype.card P'.toSubgroup := by
      simpa only [Nat.card_eq_fintype_card] using hcard_eq
    have hsurj := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hfc⟩).2
    refine le_antisymm hQP' (fun x hx => ?_)
    obtain ⟨⟨y, hy⟩, hyx⟩ := hsurj ⟨x, hx⟩
    have hxy : y = x := congrArg Subtype.val hyx
    exact hxy ▸ hy
  have hP'_norm : P'.Normal := hQP'_eq ▸ hQ_norm
  have : Subsingleton (Sylow p G) := sylow_subsingleton_of_normal P'
  have hPP' : P = P' := Subsingleton.elim P P'
  rwa [hPP']

/-- The nilpotent residual of a group `H`: intersection of all normal subgroups with nilpotent
quotient. -/
def nilRes (H : Type*) [Group H] : Subgroup H :=
  sInf {N : Subgroup H | ∃ (_ : N.Normal), Group.IsNilpotent (H ⧸ N)}

lemma nilRes_le {H : Type*} [Group H] {N : Subgroup H} [N.Normal]
    (hN : Group.IsNilpotent (H ⧸ N)) : nilRes H ≤ N :=
  sInf_le ⟨‹N.Normal›, hN⟩

instance nilRes_normal (H : Type*) [Group H] : (nilRes H).Normal := by
  constructor
  intro n hn g
  rw [nilRes, Subgroup.mem_sInf] at hn ⊢
  intro N hN
  exact hN.1.conj_mem n (hn N hN) g

lemma isNilpotent_of_injective {G H : Type*} [Group G] [Group H] [Group.IsNilpotent H]
    (f : G →* H) (hf : Function.Injective f) : Group.IsNilpotent G := by
  let e : G ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun x y h => hf (Subtype.ext_iff.mp h), f.rangeRestrict_surjective⟩
  exact Group.nilpotent_of_mulEquiv e.symm

lemma nilRes_characteristic (H : Type*) [Group H] : (nilRes H).Characteristic := by
  rw [Subgroup.characteristic_iff_comap_le]
  intro e x hx
  rw [Subgroup.mem_comap] at hx
  rw [nilRes, Subgroup.mem_sInf]
  intro N ⟨hN, hNil⟩
  have hN' : (N.comap e.symm.toMonoidHom).Normal := Subgroup.Normal.comap hN e.symm.toMonoidHom
  have hNil' : Group.IsNilpotent (H ⧸ N.comap e.symm.toMonoidHom) := by
    let φ : (H ⧸ N.comap e.symm.toMonoidHom) →* (H ⧸ N) :=
      QuotientGroup.lift (N.comap e.symm.toMonoidHom) ((QuotientGroup.mk' N).comp e.symm.toMonoidHom)
        (fun y hy => (QuotientGroup.eq_one_iff _).mpr hy)
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      intro q hq
      induction q using QuotientGroup.induction_on with
      | H y =>
        change QuotientGroup.mk (e.symm y) = 1 at hq
        rw [QuotientGroup.eq_one_iff] at hq ⊢
        exact hq
    exact isNilpotent_of_injective φ hinj
  have hmem := (Subgroup.mem_sInf.mp hx) (N.comap e.symm.toMonoidHom) ⟨hN', hNil'⟩
  simpa using hmem

lemma isNilpotent_quotient_inf {H : Type*} [Group H] (N₁ N₂ : Subgroup H)
    [N₁.Normal] [N₂.Normal] [Group.IsNilpotent (H ⧸ N₁)] [Group.IsNilpotent (H ⧸ N₂)] :
    Group.IsNilpotent (H ⧸ (N₁ ⊓ N₂)) := by
  let φ : (H ⧸ (N₁ ⊓ N₂)) →* (H ⧸ N₁) × (H ⧸ N₂) :=
    QuotientGroup.lift (N₁ ⊓ N₂)
      ((QuotientGroup.mk' N₁).prod (QuotientGroup.mk' N₂))
      (fun x ⟨h1, h2⟩ => Prod.ext ((QuotientGroup.eq_one_iff _).mpr h1)
        ((QuotientGroup.eq_one_iff _).mpr h2))
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H x =>
      have h1 : QuotientGroup.mk (s := N₁) x = 1 := congrArg Prod.fst hq
      have h2 : QuotientGroup.mk (s := N₂) x = 1 := congrArg Prod.snd hq
      rw [QuotientGroup.eq_one_iff] at h1 h2 ⊢
      exact ⟨h1, h2⟩
  exact isNilpotent_of_injective φ hinj

instance nilRes_quotient_isNilpotent (H : Type*) [Group H] [Finite H] :
    Group.IsNilpotent (H ⧸ nilRes H) := by
  classical
  let S : Finset (Subgroup H) :=
    (Set.toFinite {N : Subgroup H | ∃ (_ : N.Normal), Group.IsNilpotent (H ⧸ N)}).toFinset
  have hS_eq : nilRes H = S.inf id := by
    unfold nilRes
    rw [Finset.inf_id_eq_sInf, Set.Finite.coe_toFinset]
  have hstep : ∀ (T : Finset (Subgroup H)),
      (∀ N ∈ T, ∃ (_ : N.Normal), Group.IsNilpotent (H ⧸ N)) →
      ∃ (_ : (T.inf id).Normal), Group.IsNilpotent (H ⧸ T.inf id) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.inf_empty]
      refine ⟨Subgroup.normal_top, ?_⟩
      have : Subsingleton (H ⧸ (⊤ : Subgroup H)) :=
        ⟨fun a b => by
          induction a using QuotientGroup.induction_on with | H x =>
          induction b using QuotientGroup.induction_on with | H y =>
          rw [QuotientGroup.eq]; trivial⟩
      infer_instance
    | @insert N T hNT ih =>
      intro hT
      obtain ⟨hN1, hN2⟩ := hT N (Finset.mem_insert_self N T)
      obtain ⟨hT1, hT2⟩ := ih (fun M hM => hT M (Finset.mem_insert_of_mem hM))
      rw [Finset.inf_insert, id_eq]
      exact ⟨Subgroup.normal_inf_normal N (T.inf id), isNilpotent_quotient_inf N (T.inf id)⟩
  obtain ⟨_, hres⟩ := hstep S (fun N hN => by simpa [S] using hN)
  exact Group.nilpotent_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hS_eq.symm)

/-- Nilpotent residual of a subgroup `H ≤ G`, viewed as a subgroup of `G`. -/
def nilResSub {G : Type*} [Group G] (H : Subgroup G) : Subgroup G :=
  (nilRes H).map H.subtype

lemma nilResSub_le {G : Type*} [Group G] (H : Subgroup G) : nilResSub H ≤ H := by
  rintro x ⟨h, _, rfl⟩; exact h.2

lemma nilResSub_mono {G : Type*} [Group G] [Finite G] {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    nilResSub H₁ ≤ nilResSub H₂ := by
  rintro x ⟨a, ha, rfl⟩
  let N : Subgroup H₁ := (nilRes H₂).comap (Subgroup.inclusion h)
  have hN_norm : N.Normal := Subgroup.Normal.comap (nilRes_normal H₂) _
  have hN_nil : Group.IsNilpotent (H₁ ⧸ N) := by
    let φ : (H₁ ⧸ N) →* (H₂ ⧸ nilRes H₂) :=
      QuotientGroup.lift N ((QuotientGroup.mk' (nilRes H₂)).comp (Subgroup.inclusion h))
        (fun y hy => (QuotientGroup.eq_one_iff _).mpr hy)
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      intro q hq
      induction q using QuotientGroup.induction_on with | H y =>
      change QuotientGroup.mk (Subgroup.inclusion h y) = 1 at hq
      rw [QuotientGroup.eq_one_iff] at hq ⊢
      exact hq
    exact isNilpotent_of_injective φ hinj
  have haN : a ∈ N := nilRes_le hN_nil ha
  exact ⟨Subgroup.inclusion h a, haN, rfl⟩

lemma nilResSub_normal_of_normal {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H ≤ K) (hN : (H.subgroupOf K).Normal) :
    ((nilResSub H).subgroupOf K).Normal := by
  constructor
  intro ⟨x, hxK⟩ hx ⟨k, hkK⟩
  obtain ⟨⟨a, haH⟩, haRes, hax⟩ := hx
  have hax' : a = x := hax
  subst hax'
  have hconjH : k * a * k⁻¹ ∈ H := hN.conj_mem ⟨a, hHK haH⟩ haH ⟨k, hkK⟩
  refine ⟨⟨k * a * k⁻¹, hconjH⟩, ?_, rfl⟩
  let e : H ≃* H :=
    { toFun := fun y => ⟨k * y.1 * k⁻¹, hN.conj_mem ⟨y.1, hHK y.2⟩ y.2 ⟨k, hkK⟩⟩
      invFun := fun y => ⟨k⁻¹ * y.1 * k, by
        have h := hN.conj_mem ⟨y.1, hHK y.2⟩ y.2 ⟨k⁻¹, K.inv_mem hkK⟩
        change k⁻¹ * y.1 * (k⁻¹)⁻¹ ∈ H at h
        rwa [inv_inv] at h⟩
      left_inv := fun y => by ext; change k⁻¹ * (k * y.1 * k⁻¹) * k = y.1; group
      right_inv := fun y => by ext; change k * (k⁻¹ * y.1 * k) * k⁻¹ = y.1; group
      map_mul' := fun y z => by
        ext; change k * (y.1 * z.1) * k⁻¹ = (k * y.1 * k⁻¹) * (k * z.1 * k⁻¹); group }
  have hchar := (Subgroup.characteristic_iff_map_eq.mp (nilRes_characteristic H)) e
  rw [← hchar]
  exact ⟨⟨a, haH⟩, haRes, rfl⟩

lemma nilResSub_sup_normal_nilpotent {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) (hH : H.IsSubnormal) [N.Normal] [Group.IsNilpotent N] :
    nilResSub (H ⊔ N) = nilResSub H := by
  have main : ∀ (X : Subgroup G) (A : Subgroup G), A ≤ X → N ≤ X → A ⊔ N = X →
      (A.subgroupOf X).IsSubnormal → nilResSub X = nilResSub A := by
    intro X A hAX hNX hANX hsn
    generalize hS : A.subgroupOf X = S at hsn
    revert A
    induction hsn with
    | top =>
      intro A hAX hANX hS
      have hAeq : A = X := by
        refine le_antisymm hAX (fun x hx => ?_)
        have : (⟨x, hx⟩ : X) ∈ (⊤ : Subgroup X) := trivial
        rw [← hS] at this
        exact this
      rw [hAeq]
    | step S Y hSY hYsn hSN ih =>
      intro A hAX hANX hS
      let B : Subgroup G := Y.map X.subtype
      have hBX : B ≤ X := by rintro x ⟨y, _, rfl⟩; exact y.2
      have hAB : A ≤ B := by
        intro a ha
        have haS : (⟨a, hAX ha⟩ : X) ∈ S := by rw [← hS]; exact ha
        exact ⟨⟨a, hAX ha⟩, hSY haS, rfl⟩
      have hBY : B.subgroupOf X = Y := by
        ext ⟨x, hx⟩
        change (∃ y ∈ Y, y.1 = x) ↔ ⟨x, hx⟩ ∈ Y
        constructor
        · rintro ⟨⟨y, hyX⟩, hyY, rfl⟩; exact hyY
        · intro h; exact ⟨⟨x, hx⟩, h, rfl⟩
      have hB_sup : B ⊔ N = X := le_antisymm (sup_le hBX hNX) (hANX ▸ sup_le_sup_right hAB N)
      have hnilX_B : nilResSub X = nilResSub B := ih B hBX hB_sup hBY
      rw [hnilX_B]
      have hA_norm_B : (A.subgroupOf B).Normal := by
        constructor
        intro ⟨x, hxB⟩ hxA ⟨b, hbB⟩
        have hbY : (⟨b, hBX hbB⟩ : X) ∈ Y := by rw [← hBY]; exact hbB
        have hxS : (⟨x, hAX hxA⟩ : X) ∈ S := by rw [← hS]; exact hxA
        have hres := hSN.conj_mem ⟨⟨x, hAX hxA⟩, hSY hxS⟩ hxS ⟨⟨b, hBX hbB⟩, hbY⟩
        rw [← hS] at hres
        exact hres
      have hK_norm_B : ((nilResSub A).subgroupOf B).Normal :=
        nilResSub_normal_of_normal hAB hA_norm_B
      let K : Subgroup B := (nilResSub A).subgroupOf B
      have : K.Normal := hK_norm_B
      have hquot_nil : Group.IsNilpotent (B ⧸ K) := by
        let qA : Subgroup (B ⧸ K) := (A.subgroupOf B).map (QuotientGroup.mk' K)
        let qN : Subgroup (B ⧸ K) := (N.subgroupOf B).map (QuotientGroup.mk' K)
        have : (A.subgroupOf B).Normal := hA_norm_B
        have : (N.subgroupOf B).Normal := Subgroup.Normal.comap ‹N.Normal› B.subtype
        have : qA.Normal := Subgroup.Normal.map ‹(A.subgroupOf B).Normal› _ (QuotientGroup.mk'_surjective K)
        have : qN.Normal := Subgroup.Normal.map ‹(N.subgroupOf B).Normal› _ (QuotientGroup.mk'_surjective K)
        have hqA_nil : Group.IsNilpotent qA := by
          let f : A →* qA :=
            { toFun := fun a => ⟨QuotientGroup.mk ⟨a.1, hAB a.2⟩, ⟨⟨a.1, hAB a.2⟩, a.2, rfl⟩⟩
              map_one' := rfl
              map_mul' := fun _ _ => rfl }
          have hfsurj : Function.Surjective f := by
            rintro ⟨_, ⟨⟨b, hbB⟩, hbA, rfl⟩⟩
            exact ⟨⟨b, hbA⟩, rfl⟩
          have hfker : nilRes A ≤ f.ker := by
            intro a ha
            change (⟨QuotientGroup.mk ⟨a.1, hAB a.2⟩, _⟩ : qA) = 1
            ext
            change QuotientGroup.mk (s := K) ⟨a.1, hAB a.2⟩ = 1
            rw [QuotientGroup.eq_one_iff]
            exact ⟨a, ha, rfl⟩
          let g : (A ⧸ nilRes A) →* qA := QuotientGroup.lift (nilRes A) f hfker
          have hgsurj : Function.Surjective g := fun y => by
            obtain ⟨a, rfl⟩ := hfsurj y
            exact ⟨QuotientGroup.mk a, rfl⟩
          exact Group.nilpotent_of_surjective g hgsurj
        have hqN_nil : Group.IsNilpotent qN := by
          let f : (N.subgroupOf B) →* qN :=
            { toFun := fun x => ⟨QuotientGroup.mk x.1, ⟨x.1, x.2, rfl⟩⟩
              map_one' := rfl
              map_mul' := fun _ _ => rfl }
          have hfsurj : Function.Surjective f := by
            rintro ⟨_, ⟨b, hbN, rfl⟩⟩
            exact ⟨⟨b, hbN⟩, rfl⟩
          have hNB_nil : Group.IsNilpotent (N.subgroupOf B) := by
            let ι : (N.subgroupOf B) →* N :=
              { toFun := fun x => ⟨x.1.1, x.2⟩
                map_one' := rfl
                map_mul' := fun _ _ => rfl }
            have hinj : Function.Injective ι := fun x y h => by
              rcases x with ⟨⟨x, hxB⟩, hxN⟩; rcases y with ⟨⟨y, hyB⟩, hyN⟩
              have hxy : x = y := by injection h
              subst hxy; rfl
            exact isNilpotent_of_injective ι hinj
          exact Group.nilpotent_of_surjective f hfsurj
        have hsup_top : qA ⊔ qN = ⊤ := by
          rw [eq_top_iff]
          intro q _
          induction q using QuotientGroup.induction_on with | H b =>
          have hbX : b.1 ∈ A ⊔ N := hANX.symm ▸ hBX b.2
          obtain ⟨a, haA, n, hnN, hEq⟩ := mem_sup_of_normal_right hbX
          have hnB : n ∈ B := by
            have : n = a⁻¹ * b.1 := eq_inv_mul_of_mul_eq hEq
            rw [this]
            exact B.mul_mem (B.inv_mem (hAB haA)) b.2
          have hb_eq : b = ⟨a, hAB haA⟩ * ⟨n, hnB⟩ := Subtype.ext hEq.symm
          rw [hb_eq]
          change QuotientGroup.mk (s := K) (⟨a, hAB haA⟩ * ⟨n, hnB⟩) ∈ qA ⊔ qN
          rw [QuotientGroup.mk_mul]
          exact Subgroup.mul_mem _ (le_sup_left (b := qN) ⟨⟨a, hAB haA⟩, haA, rfl⟩)
            (le_sup_right (a := qA) ⟨⟨n, hnB⟩, hnN, rfl⟩)
        exact isNilpotent_sup_of_normal qA qN hsup_top
      have hle1 : nilResSub B ≤ nilResSub A := by
        rintro x ⟨b, hb, rfl⟩
        exact nilRes_le hquot_nil hb
      exact le_antisymm hle1 (nilResSub_mono hAB)
  exact main (H ⊔ N) H le_sup_left le_sup_right rfl hH.subgroupOf

lemma normal_nilpotent_le_normalizer_nilResSub {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) (hH : H.IsSubnormal) [N.Normal] [Group.IsNilpotent N] :
    N ≤ Subgroup.normalizer (nilResSub H : Set G) := by
  have heq := nilResSub_sup_normal_nilpotent H N hH
  intro n hn x
  rw [← heq]
  have hnorm : ((nilResSub (H ⊔ N)).subgroupOf (H ⊔ N)).Normal := by
    have : (H ⊔ N).subgroupOf (H ⊔ N) = ⊤ := Subgroup.subgroupOf_self _
    have htop : ((H ⊔ N).subgroupOf (H ⊔ N)).Normal := this ▸ Subgroup.normal_top
    exact nilResSub_normal_of_normal le_rfl htop
  have hnHN : n ∈ H ⊔ N := le_sup_right (a := H) hn
  constructor
  · intro hx
    have hxHN : x ∈ H ⊔ N := nilResSub_le (H ⊔ N) hx
    exact hnorm.conj_mem ⟨x, hxHN⟩ hx ⟨n, hnHN⟩
  · intro hnx
    have hnxHN : n * x * n⁻¹ ∈ H ⊔ N := nilResSub_le (H ⊔ N) hnx
    have h := hnorm.conj_mem ⟨n * x * n⁻¹, hnxHN⟩ hnx ⟨n⁻¹, (H ⊔ N).inv_mem hnHN⟩
    change n⁻¹ * (n * x * n⁻¹) * (n⁻¹)⁻¹ ∈ nilResSub (H ⊔ N) at h
    have hsimp : n⁻¹ * (n * x * n⁻¹) * (n⁻¹)⁻¹ = x := by group
    rwa [hsimp] at h

/-! ### Section 4: Centralizer of the nilpotent residual `C_G(K) ≤ K` -/

lemma normal_iSup_of_normal {G : Type*} [Group G] {ι : Sort*} {f : ι → Subgroup G}
    (hf : ∀ i, (f i).Normal) : (⨆ i, f i).Normal := by
  constructor
  intro n hn g
  rw [Subgroup.iSup_eq_closure] at hn ⊢
  refine Subgroup.closure_induction ?_ (by simp)
    (fun x y _ _ hx hy => by
      have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
      rw [this]; exact Subgroup.mul_mem _ hx hy)
    (fun x _ hx => by
      have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [this]; exact Subgroup.inv_mem _ hx) hn
  rintro x ⟨S, ⟨i, rfl⟩, hx⟩
  exact Subgroup.subset_closure ⟨f i, ⟨i, rfl⟩, (hf i).conj_mem x hx g⟩

lemma sylow_commute_of_ne {Q : Type*} [Group Q] [Finite Q] [Group.IsNilpotent Q]
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hne : p ≠ q)
    (P : Sylow p Q) (R : Sylow q Q) :
    ∀ x ∈ (P : Subgroup Q), ∀ y ∈ (R : Subgroup Q), x * y = y * x := by
  have hdisj : (P : Subgroup Q) ⊓ (R : Subgroup Q) = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hzP, hzR⟩
    have h1 : orderOf z ∣ Nat.card P := by
      have h := orderOf_dvd_natCard (⟨z, hzP⟩ : P)
      rwa [← Subgroup.orderOf_coe] at h
    have h2 : orderOf z ∣ Nat.card R := by
      have h := orderOf_dvd_natCard (⟨z, hzR⟩ : R)
      rwa [← Subgroup.orderOf_coe] at h
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup'
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp R.isPGroup'
    rw [ha] at h1; rw [hb] at h2
    have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
      ((Nat.coprime_primes hp.out hq.out).mpr hne).pow a b
    have hord : orderOf z = 1 := Nat.eq_one_of_dvd_coprimes hcop h1 h2
    exact orderOf_eq_one_iff.mp hord
  intro x hx y hy
  have hPnorm : (P : Subgroup Q).Normal := inferInstance
  have hRnorm : (R : Subgroup Q).Normal := inferInstance
  have hcomm : x * y * x⁻¹ * y⁻¹ ∈ (P : Subgroup Q) ⊓ (R : Subgroup Q) := by
    refine ⟨?_, ?_⟩
    · have : x * (y * x⁻¹ * y⁻¹) ∈ (P : Subgroup Q) :=
        P.toSubgroup.mul_mem hx (hPnorm.conj_mem x⁻¹ (P.toSubgroup.inv_mem hx) y)
      have heq : x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) := by group
      rwa [heq]
    · exact R.toSubgroup.mul_mem (hRnorm.conj_mem y hy x) (R.toSubgroup.inv_mem hy)
  rw [hdisj, Subgroup.mem_bot] at hcomm
  have := congrArg (· * (y * x)) hcomm
  simpa [mul_assoc] using this

/-- The Hall `p'`-subgroup of a finite nilpotent group `Q`. -/
def pPrimeSubgroup (Q : Type*) [Group Q] [Finite Q] [Group.IsNilpotent Q] (p : ℕ) : Subgroup Q :=
  ⨆ (q : ℕ) (_ : Fact q.Prime) (_ : q ≠ p) (R : Sylow q Q), (R : Subgroup Q)

lemma pPrimeSubgroup_normal (Q : Type*) [Group Q] [Finite Q] [Group.IsNilpotent Q] (p : ℕ) :
    (pPrimeSubgroup Q p).Normal := by
  unfold pPrimeSubgroup
  exact normal_iSup_of_normal fun q => normal_iSup_of_normal fun _ =>
    normal_iSup_of_normal fun _ => normal_iSup_of_normal fun R => inferInstance

lemma pPrimeSubgroup_commute_sylow {Q : Type*} [Group Q] [Finite Q] [Group.IsNilpotent Q]
    {p : ℕ} [Fact p.Prime] (P : Sylow p Q) :
    ∀ x ∈ (P : Subgroup Q), ∀ y ∈ pPrimeSubgroup Q p, x * y = y * x := by
  intro x hx y hy
  have hle : pPrimeSubgroup Q p ≤ Subgroup.centralizer ({x} : Set Q) := by
    unfold pPrimeSubgroup
    refine iSup_le fun q => iSup_le fun hq => iSup_le fun hne => iSup_le fun R => ?_
    intro r hr z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    exact sylow_commute_of_ne hne.symm P R z hx r hr
  exact hle hy x rfl

lemma pPrimeSubgroup_coprime_card {Q : Type*} [Group Q] [Finite Q] [Group.IsNilpotent Q]
    (p : ℕ) [hp : Fact p.Prime] :
    Nat.Coprime (Nat.card (pPrimeSubgroup Q p)) p := by
  have hprime_card : ∀ (q : ℕ) [hq : Fact q.Prime], q ≠ p → ∀ (R : Sylow q Q),
      Nat.Coprime (Nat.card (R : Subgroup Q)) p := by
    intro q hq hne R
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp R.isPGroup'
    rw [hk]
    exact ((Nat.coprime_primes hq.out hp.out).mpr hne).pow_left k
  have hsup_cop : ∀ (A B : Subgroup Q) [A.Normal],
      Nat.Coprime (Nat.card A) p → Nat.Coprime (Nat.card B) p →
      Nat.Coprime (Nat.card (A ⊔ B : Subgroup Q)) p := by
    intro A B _ hA hB
    have hmul := card_sup_mul_card_inf A B
    exact (hA.mul_left hB).coprime_dvd_left ⟨Nat.card (A ⊓ B : Subgroup Q), hmul.symm⟩
  classical
  let S : Finset (Subgroup Q) :=
    (Set.toFinite {M : Subgroup Q | ∃ (q : ℕ) (_ : Fact q.Prime) (_ : q ≠ p) (R : Sylow q Q),
      M = (R : Subgroup Q)}).toFinset
  have hSeq : pPrimeSubgroup Q p = S.sup (id : Subgroup Q → Subgroup Q) := by
    refine le_antisymm ?_ ?_
    · unfold pPrimeSubgroup
      refine iSup_le fun q => iSup_le fun hq => iSup_le fun hne => iSup_le fun R => ?_
      have hmem : (R : Subgroup Q) ∈ S := by
        simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨q, hq, hne, R, rfl⟩
      exact Finset.le_sup (f := (id : Subgroup Q → Subgroup Q)) hmem
    · refine Finset.sup_le fun M hM => ?_
      simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hM
      obtain ⟨q, hq, hne, R, rfl⟩ := hM
      unfold pPrimeSubgroup
      exact le_iSup_of_le q (le_iSup_of_le hq (le_iSup_of_le hne (le_iSup_of_le R le_rfl)))
  have hstep : ∀ (T : Finset (Subgroup Q)),
      (∀ M ∈ T, M.Normal ∧ Nat.Coprime (Nat.card M) p) →
      (T.sup (id : Subgroup Q → Subgroup Q)).Normal ∧
        Nat.Coprime (Nat.card ↥(T.sup (id : Subgroup Q → Subgroup Q))) p := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sup_empty]
      refine ⟨Subgroup.normal_bot, ?_⟩
      rw [Subgroup.card_bot]
      exact Nat.coprime_one_left p
    | @insert M T hMT ih =>
      intro hT
      have hM := hT M (Finset.mem_insert_self M T)
      have hT' := ih (fun N hN => hT N (Finset.mem_insert_of_mem hN))
      have : M.Normal := hM.1
      have : (T.sup (id : Subgroup Q → Subgroup Q)).Normal := hT'.1
      rw [Finset.sup_insert, id_eq]
      exact ⟨Subgroup.sup_normal M (T.sup id), hsup_cop M (T.sup id) hM.2 hT'.2⟩
  have hfin := hstep S (fun M hM => by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hM
    obtain ⟨q, hq, hne, R, rfl⟩ := hM
    exact ⟨inferInstance, hprime_card q hne R⟩)
  rw [hSeq]
  exact hfin.2

lemma mem_sylow_of_isPGroup_elem {Q : Type*} [Group Q] [Finite Q] [Group.IsNilpotent Q]
    {p : ℕ} [Fact p.Prime] (P : Sylow p Q) {a : Q} (ha : ∃ k : ℕ, a ^ p ^ k = 1) :
    a ∈ (P : Subgroup Q) := by
  have hp_zpow : IsPGroup p (Subgroup.zpowers a) := by
    rw [isPGroup_iff_pow_pow_eq_one]
    rintro ⟨_, m, rfl⟩
    obtain ⟨k, hk⟩ := ha
    refine ⟨k, ?_⟩
    ext
    change (a ^ m) ^ p ^ k = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk, one_zpow]
  obtain ⟨P', hP'⟩ := hp_zpow.exists_le_sylow
  have : Subsingleton (Sylow p Q) := sylow_subsingleton_of_normal P
  have heq : P' = P := Subsingleton.elim P' P
  rw [← heq]
  exact hP' (Subgroup.mem_zpowers a)

/-- In a finite nilpotent group `Q`, any subgroup `K` containing all Sylow subgroups equals `⊤`. -/
lemma eq_top_of_sylow_le {Q : Type*} [Group Q] [Finite Q] [Group.IsNilpotent Q]
    (K : Subgroup Q) (hK : ∀ (q : ℕ) [Fact q.Prime] (R : Sylow q Q), (R : Subgroup Q) ≤ K) :
    K = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hgen : ∀ n : ℕ, 0 < n → ∀ x : Q, x ^ n = 1 → x ∈ K := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn x hx
      by_cases hn1 : n = 1
      · subst hn1; simp at hx; subst hx; exact K.one_mem
      · let q := n.minFac
        have hq : q.Prime := Nat.minFac_prime hn1
        have : Fact q.Prime := ⟨hq⟩
        let k := n.factorization q
        let qk := q ^ k
        have hqk : qk ∣ n := Nat.ordProj_dvd n q
        let m := n / qk
        have hnm : qk * m = n := Nat.mul_div_cancel' hqk
        have hcop : Nat.Coprime qk m := by
          have : ¬ q ∣ m := by
            intro hqm
            obtain ⟨r, hr⟩ := hqm
            have : q ^ (k + 1) ∣ n := ⟨r, by rw [← hnm, hr, pow_succ]; ring⟩
            have hle := (Nat.Prime.pow_dvd_iff_le_factorization hq hn.ne').mp this
            omega
          exact (hq.coprime_iff_not_dvd.mpr this).pow_left k
        have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hnm; omega
        have hqk_gt1 : 1 < qk :=
          one_lt_pow₀ hq.one_lt (Nat.Prime.factorization_pos_of_dvd hq hn.ne' (Nat.minFac_dvd n)).ne'
        have hm_lt : m < n := by nlinarith
        have hbez := Nat.gcd_eq_gcd_ab qk m
        rw [hcop.gcd_eq_one] at hbez
        let a : Q := x ^ (Nat.gcdB qk m * (m : ℤ))
        let b : Q := x ^ (Nat.gcdA qk m * (qk : ℤ))
        have hxab : x = b * a := by
          dsimp only [a, b]
          rw [← zpow_add]
          have hexp : Nat.gcdA qk m * (qk : ℤ) + Nat.gcdB qk m * (m : ℤ) = 1 := by
            have h1 : (1 : ℤ) = (qk : ℤ) * Nat.gcdA qk m + (m : ℤ) * Nat.gcdB qk m := by
              simpa using hbez
            linarith
          rw [hexp, zpow_one]
        have ha_pow : a ^ qk = 1 := by
          dsimp only [a]
          rw [← zpow_natCast, ← zpow_mul]
          have : Nat.gcdB qk m * (m : ℤ) * (qk : ℤ) = (n : ℤ) * Nat.gcdB qk m := by
            have hnmZ : (qk : ℤ) * (m : ℤ) = (n : ℤ) := by exact_mod_cast hnm
            linarith [show Nat.gcdB qk m * (m : ℤ) * (qk : ℤ) = (qk : ℤ) * (m : ℤ) * Nat.gcdB qk m by ring,
                      show (qk : ℤ) * (m : ℤ) * Nat.gcdB qk m = (n : ℤ) * Nat.gcdB qk m by rw [hnmZ]]
          rw [this, zpow_mul, zpow_natCast, hx, one_zpow]
        have hb_pow : b ^ m = 1 := by
          dsimp only [b]
          rw [← zpow_natCast, ← zpow_mul]
          have : Nat.gcdA qk m * (qk : ℤ) * (m : ℤ) = (n : ℤ) * Nat.gcdA qk m := by
            have hnmZ : (qk : ℤ) * (m : ℤ) = (n : ℤ) := by exact_mod_cast hnm
            calc Nat.gcdA qk m * (qk : ℤ) * (m : ℤ)
                = ((qk : ℤ) * (m : ℤ)) * Nat.gcdA qk m := by ring
              _ = (n : ℤ) * Nat.gcdA qk m := by rw [hnmZ]
          rw [this, zpow_mul, zpow_natCast, hx, one_zpow]
        have ha_mem : a ∈ K := by
          let R : Sylow q Q := Classical.arbitrary _
          exact hK q R (mem_sylow_of_isPGroup_elem R ⟨k, ha_pow⟩)
        have hb_mem : b ∈ K := ih m hm_lt hm_pos b hb_pow
        rw [hxab]
        exact K.mul_mem hb_mem ha_mem
  exact hgen (orderOf g) (orderOf_pos g) g (pow_orderOf_eq_one g)

lemma pPrimeSubgroup_sup_sylow_eq_top {Q : Type*} [Group Q] [Finite Q] [Group.IsNilpotent Q]
    {p : ℕ} [Fact p.Prime] (P : Sylow p Q) :
    pPrimeSubgroup Q p ⊔ (P : Subgroup Q) = ⊤ := by
  refine eq_top_of_sylow_le (pPrimeSubgroup Q p ⊔ (P : Subgroup Q)) ?_
  intro q hq R
  by_cases hqp : q = p
  · subst hqp
    have : Subsingleton (Sylow q Q) := sylow_subsingleton_of_normal P
    have heq : R = P := Subsingleton.elim R P
    rw [heq]; exact le_sup_right
  · refine le_trans ?_ (le_sup_left (b := (P : Subgroup Q)))
    unfold pPrimeSubgroup
    exact le_iSup_of_le q (le_iSup_of_le hq (le_iSup_of_le hqp (le_iSup_of_le R le_rfl)))

lemma isPGroup_quotient_pPrimeSubgroup {Q : Type*} [Group Q] [Finite Q] [Group.IsNilpotent Q]
    (p : ℕ) [Fact p.Prime] :
    have : (pPrimeSubgroup Q p).Normal := pPrimeSubgroup_normal Q p
    IsPGroup p (Q ⧸ pPrimeSubgroup Q p) := by
  have : (pPrimeSubgroup Q p).Normal := pPrimeSubgroup_normal Q p
  let P : Sylow p Q := Classical.arbitrary _
  let f : (P : Subgroup Q) →* (Q ⧸ pPrimeSubgroup Q p) :=
    (QuotientGroup.mk' (pPrimeSubgroup Q p)).comp P.toSubgroup.subtype
  have hsurj : Function.Surjective f := by
    intro q
    induction q using QuotientGroup.induction_on with | H x =>
    have hx : x ∈ (P : Subgroup Q) ⊔ pPrimeSubgroup Q p := by
      rw [sup_comm, pPrimeSubgroup_sup_sylow_eq_top P]; trivial
    obtain ⟨a, haP, r, hr, rfl⟩ := mem_sup_of_normal_right hx
    refine ⟨⟨a, haP⟩, ?_⟩
    change QuotientGroup.mk (s := pPrimeSubgroup Q p) a = QuotientGroup.mk (a * r)
    rw [QuotientGroup.eq]
    have : a⁻¹ * (a * r) = r := by group
    rw [this]; exact hr
  exact P.isPGroup'.of_surjective f hsurj

/-- Unified averaging + `p`-group fixed-point lemma: if `P` is an `H`-normalized `p`-subgroup
centralizing `K = H_∞`, and `Z ≤ P ∩ Z(P)` is `H`-normalized such that `[R, P] ≤ Z`
(where `R/K = (H/K)_{p'}`), then `C_G(H) = ⊥` forces `P ≤ Z`. -/
lemma p_group_le_of_central_quotient {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hCH : Subgroup.centralizer (H : Set G) = ⊥)
    {p : ℕ} [hp : Fact p.Prime] (P Z : Subgroup G)
    (hP_p : IsPGroup p P)
    (hHP : H ≤ Subgroup.normalizer (P : Set G))
    (hPK : P ≤ Subgroup.centralizer (nilResSub H : Set G))
    (hZP : Z ≤ P) (hZc : Z ≤ Subgroup.centralizer (P : Set G))
    (hHZ : H ≤ Subgroup.normalizer (Z : Set G))
    (hRcomm : ∀ h : H, QuotientGroup.mk (s := nilRes H) h ∈ pPrimeSubgroup (H ⧸ nilRes H) p →
      ∀ a ∈ P, h.1 * a * h.1⁻¹ * a⁻¹ ∈ Z) :
    P ≤ Z := by
  let Q := H ⧸ nilRes H
  let Qp' : Subgroup Q := pPrimeSubgroup Q p
  have hQp'_norm : Qp'.Normal := pPrimeSubgroup_normal Q p
  let RH : Subgroup H := Qp'.comap (QuotientGroup.mk' (nilRes H))
  have hRH_norm : RH.Normal := Subgroup.Normal.comap hQp'_norm _
  let R : Subgroup G := RH.map H.subtype
  have hRH_mem : ∀ h : H, h.1 ∈ R ↔ QuotientGroup.mk (s := nilRes H) h ∈ Qp' := by
    intro h
    constructor
    · rintro ⟨h', hh', heq⟩
      have : h' = h := Subtype.ext heq
      subst this; exact hh'
    · intro hh; exact ⟨h, hh, rfl⟩
  let B : Subgroup G := P ⊓ Subgroup.centralizer (R : Set G)
  have hB_eq_bot : B = ⊥ := by
    have hHB : H ≤ Subgroup.normalizer (B : Set G) := by
      intro h hh x
      have hconj_aux : ∀ (u : G) (hu : u ∈ H) (y : G), y ∈ B → u * y * u⁻¹ ∈ B := by
        intro u hu y ⟨hyP, hyR⟩
        refine ⟨(hHP hu y).mp hyP, ?_⟩
        intro r hr
        obtain ⟨hrH, hrQp', rfl⟩ := hr
        have hu_inv_r : u⁻¹ * hrH.1 * u ∈ R := by
          rw [show u⁻¹ * hrH.1 * u = (⟨u, hu⟩⁻¹ * hrH * ⟨u, hu⟩ : H).1 by rfl, hRH_mem]
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          have hc := hQp'_norm.conj_mem _ hrQp' (QuotientGroup.mk (s := nilRes H) ⟨u, hu⟩)⁻¹
          rwa [inv_inv] at hc
        have h1 := hyR (u⁻¹ * hrH.1 * u) hu_inv_r
        calc hrH.1 * (u * y * u⁻¹)
            = u * ((u⁻¹ * hrH.1 * u) * y) * u⁻¹ := by group
          _ = u * (y * (u⁻¹ * hrH.1 * u)) * u⁻¹ := by rw [h1]
          _ = (u * y * u⁻¹) * hrH.1 := by group
      constructor
      · exact hconj_aux h hh x
      · intro hhx
        have := hconj_aux h⁻¹ (H.inv_mem hh) (h * x * h⁻¹) hhx
        have hsimp : h⁻¹ * (h * x * h⁻¹) * (h⁻¹)⁻¹ = x := by group
        rwa [hsimp] at this
    let actH : H →* MulAut B :=
      { toFun := fun h =>
          { toFun := fun b => ⟨h.1 * b.1 * h.1⁻¹, (hHB h.2 b.1).mp b.2⟩
            invFun := fun b => ⟨h.1⁻¹ * b.1 * h.1, by
              have := (hHB (H.inv_mem h.2) b.1).mp b.2
              simpa using this⟩
            left_inv := fun b => by ext; change h.1⁻¹ * (h.1 * b.1 * h.1⁻¹) * h.1 = b.1; group
            right_inv := fun b => by ext; change h.1 * (h.1⁻¹ * b.1 * h.1) * h.1⁻¹ = b.1; group
            map_mul' := fun b₁ b₂ => by
              ext; change h.1 * (b₁.1 * b₂.1) * h.1⁻¹ = (h.1 * b₁.1 * h.1⁻¹) * (h.1 * b₂.1 * h.1⁻¹); group }
        map_one' := by ext b; simp
        map_mul' := fun h₁ h₂ => by ext b; simp [mul_assoc] }
    have hRH_ker : RH ≤ actH.ker := by
      intro h hh
      ext b
      change h.1 * b.1 * h.1⁻¹ = b.1
      have hr : h.1 ∈ R := (hRH_mem h).mpr hh
      have hcomm := b.2.2 h.1 hr
      rw [hcomm]; group
    let actQ : (H ⧸ RH) →* MulAut B := QuotientGroup.lift RH actH hRH_ker
    let : MulAction (H ⧸ RH) B := MulAction.compHom B actQ
    have hQuotP : IsPGroup p (H ⧸ RH) := by
      let ψ : (H ⧸ RH) →* (Q ⧸ Qp') :=
        QuotientGroup.lift RH ((QuotientGroup.mk' Qp').comp (QuotientGroup.mk' (nilRes H)))
          (fun h hh => (QuotientGroup.eq_one_iff _).mpr hh)
      have hinj : Function.Injective ψ := by
        rw [injective_iff_map_eq_one]
        intro x hx
        induction x using QuotientGroup.induction_on with | H h =>
        change QuotientGroup.mk (s := Qp') (QuotientGroup.mk (s := nilRes H) h) = 1 at hx
        rw [QuotientGroup.eq_one_iff] at hx ⊢
        exact hx
      exact (isPGroup_quotient_pPrimeSubgroup (Q := Q) p).of_injective ψ hinj
    have hfix_sub : Subsingleton (MulAction.fixedPoints (H ⧸ RH) B) := by
      refine ⟨fun ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ => ?_⟩
      have h1 : ∀ b : B, b ∈ MulAction.fixedPoints (H ⧸ RH) B → b = 1 := by
        intro b hb
        have hbC : b.1 ∈ Subgroup.centralizer (H : Set G) := by
          intro h hh
          have hact := hb (QuotientGroup.mk ⟨h, hh⟩)
          have hval : h * b.1 * h⁻¹ = b.1 := congrArg Subtype.val hact
          exact eq_mul_of_mul_inv_eq hval
        rw [hCH, Subgroup.mem_bot] at hbC
        exact Subtype.ext hbC
      exact Subtype.ext ((h1 b₁ hb₁).trans (h1 b₂ hb₂).symm)
    have hfix_one : Nat.card (MulAction.fixedPoints (H ⧸ RH) B) = 1 := by
      have : Nonempty (MulAction.fixedPoints (H ⧸ RH) B) := ⟨⟨1, fun q => by
        induction q using QuotientGroup.induction_on with | H h =>
        ext; change h.1 * 1 * h.1⁻¹ = 1; group⟩⟩
      exact Nat.card_eq_one_iff_unique.mpr ⟨hfix_sub, this⟩
    have hmod : Nat.card B ≡ 1 [MOD p] := by
      have h := hQuotP.card_modEq_card_fixedPoints (α := B)
      rwa [hfix_one] at h
    have hB_p : IsPGroup p B := hP_p.of_injective (Subgroup.inclusion inf_le_left)
      (Subgroup.inclusion_injective inf_le_left)
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hB_p
    rw [hk] at hmod
    have hk0 : k = 0 := by
      cases k with
      | zero => rfl
      | succ k' =>
        have hdvd1 : p ∣ p ^ (k' + 1) := dvd_pow_self p (Nat.succ_ne_zero k')
        have hdvd2 : p ∣ 1 := by
          have : (p ^ (k' + 1)) % p = 1 % p := hmod
          rw [Nat.dvd_iff_mod_eq_zero] at hdvd1 ⊢
          rw [hdvd1] at this
          exact this.symm
        exact absurd (Nat.le_of_dvd Nat.one_pos hdvd2) (by have := hp.out.two_le; omega)
    rw [hk0, pow_zero] at hk
    have hB_sub : Subsingleton B := (Nat.card_eq_one_iff_unique.mp hk).1
    rw [eq_bot_iff]
    intro x hx
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : B) 1)
  intro a ha
  let S : Subgroup G := Subgroup.zpowers a ⊔ Z
  have hSP : S ≤ P := sup_le (Subgroup.zpowers_le.mpr ha) hZP
  have hS_comm : ∀ x y : S, x * y = y * x := by
    have hZa : Z ≤ Subgroup.centralizer ({a} : Set G) := fun z hz w hza => by
      rcases Set.mem_singleton_iff.mp hza with rfl
      exact hZc hz w ha
    have haa : Subgroup.zpowers a ≤ Subgroup.centralizer ({a} : Set G) := by
      rw [Subgroup.zpowers_le]; intro w hz; rcases Set.mem_singleton_iff.mp hz with rfl; rfl
    have hSa : S ≤ Subgroup.centralizer ({a} : Set G) := sup_le haa hZa
    have hsub : S ≤ Subgroup.centralizer (S : Set G) := by
      refine sup_le ?_ ?_
      · rw [Subgroup.zpowers_le]
        intro y hy
        exact (hSa hy a rfl).symm
      · intro z hz y hy
        exact hZc hz y (hSP hy)
    intro x y
    exact Subtype.ext (hsub y.2 x.1 x.2)
  let : CommGroup S := { (inferInstance : Group S) with mul_comm := hS_comm }
  have : Fintype Qp' := Fintype.ofFinite Qp'
  have hact_mem : ∀ h : H, QuotientGroup.mk (s := nilRes H) h ∈ Qp' → h.1 * a * h.1⁻¹ ∈ S := by
    intro h hh
    have hcomm := hRcomm h hh a ha
    have heq : h.1 * a * h.1⁻¹ = (h.1 * a * h.1⁻¹ * a⁻¹) * a := by group
    rw [heq]
    exact S.mul_mem (le_sup_right (a := Subgroup.zpowers a) hcomm)
      (le_sup_left (b := Z) (Subgroup.mem_zpowers a))
  have hact_indep : ∀ (h₁ h₂ : H),
      QuotientGroup.mk (s := nilRes H) h₁ = QuotientGroup.mk (s := nilRes H) h₂ →
      h₁.1 * a * h₁.1⁻¹ = h₂.1 * a * h₂.1⁻¹ := by
    intro h₁ h₂ heq
    rw [QuotientGroup.eq] at heq
    have hk : h₁.1⁻¹ * h₂.1 ∈ nilResSub H := ⟨h₁⁻¹ * h₂, heq, rfl⟩
    have hcomm := hPK ha (h₁.1⁻¹ * h₂.1) hk
    calc h₁.1 * a * h₁.1⁻¹
        = h₁.1 * ((h₁.1⁻¹ * h₂.1) * a * (h₁.1⁻¹ * h₂.1)⁻¹) * h₁.1⁻¹ := by
            rw [hcomm]; group
      _ = h₂.1 * a * h₂.1⁻¹ := by group
  let liftH : Qp' → H := fun q => Quotient.out q.1
  have hliftH : ∀ q : Qp', QuotientGroup.mk (s := nilRes H) (liftH q) = q.1 :=
    fun q => Quotient.out_eq q.1
  let act : Qp' → S := fun q =>
    ⟨(liftH q).1 * a * (liftH q).1⁻¹, hact_mem (liftH q) (by rw [hliftH]; exact q.2)⟩
  let y : S := ∏ q : Qp', act q
  have hy_in_B : y.1 ∈ B := by
    refine ⟨hSP y.2, ?_⟩
    intro r hr
    obtain ⟨h₀, hh₀, rfl⟩ := hr
    have hS_conj : ∀ s : S, h₀.1 * s.1 * h₀.1⁻¹ ∈ S := by
      intro s
      have hs : s.1 ∈ Subgroup.zpowers a ⊔ Z := s.2
      rw [Subgroup.sup_eq_closure] at hs
      refine Subgroup.closure_induction ?_ (by simp)
        (fun u v _ _ hu hv => by
          have : h₀.1 * (u * v) * h₀.1⁻¹ = (h₀.1 * u * h₀.1⁻¹) * (h₀.1 * v * h₀.1⁻¹) := by group
          rw [this]; exact S.mul_mem hu hv)
        (fun u _ hu => by
          have : h₀.1 * u⁻¹ * h₀.1⁻¹ = (h₀.1 * u * h₀.1⁻¹)⁻¹ := by group
          rw [this]; exact S.inv_mem hu) hs
      rintro u (hu | hu)
      · rcases hu with ⟨m, rfl⟩
        have h1 : h₀.1 * a ^ m * h₀.1⁻¹ = (h₀.1 * a * h₀.1⁻¹) ^ m := by simp
        rw [h1]
        exact S.zpow_mem (hact_mem h₀ hh₀) m
      · exact le_sup_right (a := Subgroup.zpowers a) ((hHZ h₀.2 u).mp hu)
    let c₀ : S →* S :=
      { toFun := fun s => ⟨h₀.1 * s.1 * h₀.1⁻¹, hS_conj s⟩
        map_one' := by ext; change h₀.1 * 1 * h₀.1⁻¹ = 1; group
        map_mul' := fun s₁ s₂ => by
          ext; change h₀.1 * (s₁.1 * s₂.1) * h₀.1⁻¹ = (h₀.1 * s₁.1 * h₀.1⁻¹) * (h₀.1 * s₂.1 * h₀.1⁻¹); group }
    let q₀ : Qp' := ⟨QuotientGroup.mk (s := nilRes H) h₀, hh₀⟩
    have hc₀_act : ∀ q : Qp', c₀ (act q) = act (q₀ * q) := by
      intro q
      ext
      change h₀.1 * ((liftH q).1 * a * (liftH q).1⁻¹) * h₀.1⁻¹ =
        (liftH (q₀ * q)).1 * a * (liftH (q₀ * q)).1⁻¹
      have hl : h₀.1 * ((liftH q).1 * a * (liftH q).1⁻¹) * h₀.1⁻¹ =
          (h₀ * liftH q).1 * a * (h₀ * liftH q).1⁻¹ := by simp [mul_assoc]
      rw [hl]
      apply hact_indep
      rw [QuotientGroup.mk_mul, hliftH, hliftH]; rfl
    have hc₀_y : c₀ y = y := by
      dsimp only [y]
      rw [map_prod]
      simp_rw [hc₀_act]
      exact Fintype.prod_equiv (Equiv.mulLeft q₀) _ _ (fun _ => rfl)
    have hval : h₀.1 * y.1 * h₀.1⁻¹ = y.1 := congrArg Subtype.val hc₀_y
    exact eq_mul_of_mul_inv_eq hval
  rw [hB_eq_bot, Subgroup.mem_bot] at hy_in_B
  have hy_one : y = 1 := Subtype.ext hy_in_B
  let ZS : Subgroup S := Z.subgroupOf S
  have : ZS.Normal := inferInstance
  let aS : S := ⟨a, le_sup_left (b := Z) (Subgroup.mem_zpowers a)⟩
  have hmk_act : ∀ q : Qp', QuotientGroup.mk (s := ZS) (act q) = QuotientGroup.mk aS := by
    intro q
    rw [QuotientGroup.eq]
    change (act q).1⁻¹ * a ∈ Z
    have hz : ((liftH q).1 * a * (liftH q).1⁻¹ * a⁻¹)⁻¹ ∈ Z :=
      Z.inv_mem (hRcomm (liftH q) (by rw [hliftH]; exact q.2) a ha)
    have hza : a * ((liftH q).1 * a * (liftH q).1⁻¹ * a⁻¹)⁻¹ =
        ((liftH q).1 * a * (liftH q).1⁻¹ * a⁻¹)⁻¹ * a := hZc hz a ha
    have h3 : (act q).1⁻¹ * a = ((liftH q).1 * a * (liftH q).1⁻¹ * a⁻¹)⁻¹ := by
      change ((liftH q).1 * a * (liftH q).1⁻¹)⁻¹ * a = _
      calc ((liftH q).1 * a * (liftH q).1⁻¹)⁻¹ * a
          = a⁻¹ * ((liftH q).1 * a * (liftH q).1⁻¹ * a⁻¹)⁻¹ * a := by group
        _ = a⁻¹ * (a * ((liftH q).1 * a * (liftH q).1⁻¹ * a⁻¹)⁻¹) := by rw [hza, mul_assoc]
        _ = ((liftH q).1 * a * (liftH q).1⁻¹ * a⁻¹)⁻¹ := by group
    rw [h3]; exact hz
  have hpow_Z : a ^ Nat.card Qp' ∈ Z := by
    have h1 : QuotientGroup.mk (s := ZS) y = 1 := by rw [hy_one]; rfl
    have h2 : QuotientGroup.mk (s := ZS) y = (QuotientGroup.mk aS) ^ Fintype.card Qp' := by
      dsimp only [y]
      rw [← QuotientGroup.mk'_apply, map_prod]
      simp_rw [QuotientGroup.mk'_apply, hmk_act]
      rw [Finset.prod_const, Finset.card_univ]
    rw [h2, ← Nat.card_eq_fintype_card, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
    exact h1
  have ha_ord : ∃ k : ℕ, orderOf a ∣ p ^ k := by
    obtain ⟨k, hk⟩ := isPGroup_iff_orderOf_dvd_pow.mp hP_p ⟨a, ha⟩
    exact ⟨k, by rwa [← Subgroup.orderOf_coe] at hk⟩
  obtain ⟨k, hk⟩ := ha_ord
  have hcop_a : Nat.Coprime (Nat.card Qp') (orderOf a) :=
    ((pPrimeSubgroup_coprime_card (Q := Q) p).pow_right k).coprime_dvd_right hk
  have hbez := Nat.gcd_eq_gcd_ab (Nat.card Qp') (orderOf a)
  rw [hcop_a.gcd_eq_one] at hbez
  have ha_eq : a = (a ^ Nat.card Qp') ^ Nat.gcdA (Nat.card Qp') (orderOf a) := by
    rw [← zpow_natCast, ← zpow_mul]
    have hord_z : a ^ (orderOf a : ℤ) = 1 := by rw [zpow_natCast, pow_orderOf_eq_one]
    have hbez' : (1 : ℤ) = (Nat.card Qp' : ℤ) * Nat.gcdA (Nat.card Qp') (orderOf a) +
        (orderOf a : ℤ) * Nat.gcdB (Nat.card Qp') (orderOf a) := by simpa using hbez
    have hexp : (Nat.card Qp' : ℤ) * Nat.gcdA (Nat.card Qp') (orderOf a) =
        1 - (orderOf a : ℤ) * Nat.gcdB (Nat.card Qp') (orderOf a) := by linarith
    rw [hexp, zpow_sub, zpow_one, zpow_mul, hord_z, one_zpow]
    simp
  rw [ha_eq]
  exact Z.zpow_mem hpow_Z _

lemma le_normalizer_nilResSub {G : Type*} [Group G] (H : Subgroup G) :
    H ≤ Subgroup.normalizer (nilResSub H : Set G) := by
  have hnorm : ((nilResSub H).subgroupOf H).Normal :=
    nilResSub_normal_of_normal le_rfl ((Subgroup.subgroupOf_self H) ▸ Subgroup.normal_top)
  intro h hh x
  constructor
  · intro hx; exact hnorm.conj_mem ⟨x, nilResSub_le H hx⟩ hx ⟨h, hh⟩
  · intro hhx
    have h1 := hnorm.conj_mem ⟨h * x * h⁻¹, nilResSub_le H hhx⟩ hhx ⟨h⁻¹, H.inv_mem hh⟩
    change h⁻¹ * (h * x * h⁻¹) * (h⁻¹)⁻¹ ∈ nilResSub H at h1
    have hsimp : h⁻¹ * (h * x * h⁻¹) * (h⁻¹)⁻¹ = x := by group
    rwa [hsimp] at h1

lemma centralizer_nilResSub_inf_le {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hCH : Subgroup.centralizer (H : Set G) = ⊥) :
    Subgroup.centralizer (nilResSub H : Set G) ⊓ H ≤ nilResSub H := by
  let K := nilResSub H
  let A : Subgroup G := Subgroup.centralizer (K : Set G) ⊓ H
  have hHK : H ≤ Subgroup.normalizer (K : Set G) := le_normalizer_nilResSub H
  have hHA : H ≤ Subgroup.normalizer (A : Set G) := by
    have haux : ∀ (u : G) (hu : u ∈ H) (y : G), y ∈ A → u * y * u⁻¹ ∈ A := by
      intro u hu y ⟨hyK, hyH⟩
      refine ⟨?_, H.mul_mem (H.mul_mem hu hyH) (H.inv_mem hu)⟩
      intro k hk
      have hku : u⁻¹ * k * u ∈ K := by
        have := (hHK (H.inv_mem hu) k).mp hk; simpa using this
      have h1 := hyK (u⁻¹ * k * u) hku
      calc k * (u * y * u⁻¹) = u * ((u⁻¹ * k * u) * y) * u⁻¹ := by group
        _ = u * (y * (u⁻¹ * k * u)) * u⁻¹ := by rw [h1]
        _ = (u * y * u⁻¹) * k := by group
    intro h hh x
    constructor
    · exact haux h hh x
    · intro hhx
      have h1 := haux h⁻¹ (H.inv_mem hh) (h * x * h⁻¹) hhx
      have hsimp : h⁻¹ * (h * x * h⁻¹) * (h⁻¹)⁻¹ = x := by group
      rwa [hsimp] at h1
  have hA_nil : Group.IsNilpotent A := by
    let φ : A →* (H ⧸ nilRes H) :=
      { toFun := fun a => QuotientGroup.mk ⟨a.1, a.2.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hker : φ.ker ≤ Subgroup.center A := by
      intro a ha
      rw [Subgroup.mem_center_iff]
      intro b
      ext
      have haK : a.1 ∈ K := by
        change QuotientGroup.mk (s := nilRes H) ⟨a.1, a.2.2⟩ = 1 at ha
        rw [QuotientGroup.eq_one_iff] at ha
        exact ⟨⟨a.1, a.2.2⟩, ha, rfl⟩
      exact (b.2.1 a.1 haK).symm
    exact Subgroup.isNilpotent_of_ker_le_center φ hker
  have hSylow_le : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p A),
      (P : Subgroup A) ≤ K.subgroupOf A := by
    intro p hp P
    let PG : Subgroup G := P.toSubgroup.map A.subtype
    have hPG_p : IsPGroup p PG := P.isPGroup'.map A.subtype
    have hPG_A : PG ≤ A := by rintro _ ⟨a, _, rfl⟩; exact a.2
    have hPG_K : PG ≤ Subgroup.centralizer (K : Set G) := fun x hx => (hPG_A hx).1
    have hH_PG : H ≤ Subgroup.normalizer (PG : Set G) := by
      have : Subsingleton (Sylow p A) := sylow_subsingleton_of_normal P
      have hchar : P.toSubgroup.Characteristic := Sylow.characteristic_of_subsingleton P
      have haux : ∀ (u : G) (hu : u ∈ H) (y : G), y ∈ PG → u * y * u⁻¹ ∈ PG := by
        intro u hu y hy
        obtain ⟨a, haP, rfl⟩ := hy
        have hconjA : u * a.1 * u⁻¹ ∈ A := (hHA hu a.1).mp a.2
        refine ⟨⟨u * a.1 * u⁻¹, hconjA⟩, ?_, rfl⟩
        let e : A ≃* A :=
          { toFun := fun x => ⟨u * x.1 * u⁻¹, (hHA hu x.1).mp x.2⟩
            invFun := fun x => ⟨u⁻¹ * x.1 * u, by
              have := (hHA (H.inv_mem hu) x.1).mp x.2; simpa using this⟩
            left_inv := fun x => by ext; change u⁻¹ * (u * x.1 * u⁻¹) * u = x.1; group
            right_inv := fun x => by ext; change u * (u⁻¹ * x.1 * u) * u⁻¹ = x.1; group
            map_mul' := fun x y => by
              ext; change u * (x.1 * y.1) * u⁻¹ = (u * x.1 * u⁻¹) * (u * y.1 * u⁻¹); group }
        rw [← (Subgroup.characteristic_iff_map_eq.mp hchar) e]
        exact ⟨a, haP, rfl⟩
      intro h hh x
      constructor
      · exact haux h hh x
      · intro hhx
        have h1 := haux h⁻¹ (H.inv_mem hh) (h * x * h⁻¹) hhx
        have hsimp : h⁻¹ * (h * x * h⁻¹) * (h⁻¹)⁻¹ = x := by group
        rwa [hsimp] at h1
    let Z : Subgroup G := PG ⊓ K
    have hHZ : H ≤ Subgroup.normalizer (Z : Set G) := by
      intro h hh x
      constructor
      · intro ⟨hxP, hxK⟩; exact ⟨(hH_PG hh x).mp hxP, (hHK hh x).mp hxK⟩
      · intro ⟨hxP, hxK⟩; exact ⟨(hH_PG hh x).mpr hxP, (hHK hh x).mpr hxK⟩
    have hZc : Z ≤ Subgroup.centralizer (PG : Set G) := fun z ⟨_, hzK⟩ x hx => (hPG_K hx z hzK).symm
    have hRcomm : ∀ h : H, QuotientGroup.mk (s := nilRes H) h ∈ pPrimeSubgroup (H ⧸ nilRes H) p →
        ∀ a ∈ PG, h.1 * a * h.1⁻¹ * a⁻¹ ∈ Z := by
      intro h hh a ha
      refine ⟨PG.mul_mem ((hH_PG h.2 a).mp ha) (PG.inv_mem ha), ?_⟩
      have haH : a ∈ H := (hPG_A ha).2
      have ha_pow : ∃ k : ℕ, (QuotientGroup.mk (s := nilRes H) (⟨a, haH⟩ : H)) ^ p ^ k = 1 := by
        obtain ⟨k, hk⟩ := isPGroup_iff_pow_pow_eq_one.mp hPG_p ⟨a, ha⟩
        refine ⟨k, ?_⟩
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        have h1 : a ^ p ^ k = 1 := congrArg Subtype.val hk
        have h2 : (⟨a, haH⟩ : H) ^ p ^ k = 1 := Subtype.ext h1
        rw [h2]; exact (nilRes H).one_mem
      let QP : Sylow p (H ⧸ nilRes H) := Classical.arbitrary _
      have haQP : QuotientGroup.mk (s := nilRes H) (⟨a, haH⟩ : H) ∈ (QP : Subgroup _) :=
        mem_sylow_of_isPGroup_elem QP ha_pow
      have hcommQ := pPrimeSubgroup_commute_sylow QP _ haQP _ hh
      have hmk_one : QuotientGroup.mk (s := nilRes H) (h * ⟨a, haH⟩ * h⁻¹ * ⟨a, haH⟩⁻¹) = 1 := by
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        rw [← hcommQ]; group
      rw [QuotientGroup.eq_one_iff] at hmk_one
      exact ⟨h * ⟨a, haH⟩ * h⁻¹ * ⟨a, haH⟩⁻¹, hmk_one, rfl⟩
    have hle := p_group_le_of_central_quotient H hCH PG Z hPG_p hH_PG hPG_K inf_le_left hZc hHZ hRcomm
    intro a ha
    exact (hle ⟨a, ha, rfl⟩).2
  have hA_top : K.subgroupOf A = ⊤ := eq_top_of_sylow_le (K.subgroupOf A) hSylow_le
  intro x hx
  have : (⟨x, hx⟩ : A) ∈ K.subgroupOf A := by rw [hA_top]; trivial
  exact this

lemma centralizer_nilResSub_le {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hH : H.IsSubnormal) (hCH : Subgroup.centralizer (H : Set G) = ⊥) :
    Subgroup.centralizer (nilResSub H : Set G) ≤ nilResSub H := by
  let K := nilResSub H
  let C := Subgroup.centralizer (K : Set G)
  have hC_inf : C ⊓ H ≤ K := centralizer_nilResSub_inf_le H hCH
  suffices hCH_le : C ≤ H by
    intro c hc; exact hC_inf ⟨hc, hCH_le hc⟩
  by_contra hnot
  have hHK : H ≤ Subgroup.normalizer (K : Set G) := le_normalizer_nilResSub H
  have hHC_norm : H ≤ Subgroup.normalizer (C : Set G) := by
    have haux : ∀ (u : G) (hu : u ∈ H) (y : G), y ∈ C → u * y * u⁻¹ ∈ C := by
      intro u hu y hy k hk
      have hku : u⁻¹ * k * u ∈ K := by
        have := (hHK (H.inv_mem hu) k).mp hk; simpa using this
      have h1 := hy (u⁻¹ * k * u) hku
      calc k * (u * y * u⁻¹) = u * ((u⁻¹ * k * u) * y) * u⁻¹ := by group
        _ = u * (y * (u⁻¹ * k * u)) * u⁻¹ := by rw [h1]
        _ = (u * y * u⁻¹) * k := by group
    intro h hh x
    constructor
    · exact haux h hh x
    · intro hhx
      have h1 := haux h⁻¹ (H.inv_mem hh) (h * x * h⁻¹) hhx
      have hsimp : h⁻¹ * (h * x * h⁻¹) * (h⁻¹)⁻¹ = x := by group
      rwa [hsimp] at h1
  let L : Subgroup G := H ⊔ C
  have hLC_norm : L ≤ Subgroup.normalizer (C : Set G) := sup_le hHC_norm Subgroup.le_normalizer
  have hCL_norm : (C.subgroupOf L).Normal := by
    constructor
    intro ⟨c, hcL⟩ hcC ⟨l, hlL⟩
    exact (hLC_norm hlL c).mp hcC
  have hHL_ne_top : H.subgroupOf L ≠ ⊤ := by
    intro htop
    apply hnot
    intro c hc
    have : (⟨c, le_sup_right (a := H) hc⟩ : L) ∈ H.subgroupOf L := by rw [htop]; trivial
    exact this
  have hHL_sn : (H.subgroupOf L).IsSubnormal := hH.subgroupOf
  obtain htop | ⟨M, hHltM, _, hHM_norm⟩ := Subgroup.IsSubnormal.iff_eq_top_or_exists.mp hHL_sn
  · exact hHL_ne_top htop
  -- Pick `m ∈ M` with `m ∉ H.subgroupOf L`; write `m.1 = h * c` (`h ∈ H, c ∈ C`), so `c ∈ M ⊓ C, c ∉ H`
  have hex_m : ∃ m : L, m ∈ M ∧ m ∉ H.subgroupOf L := by
    by_contra h
    push Not at h
    exact hHltM.ne (le_antisymm hHltM.le h)
  obtain ⟨m, hmM, hmH⟩ := hex_m
  have hm_sup : m ∈ H.subgroupOf L ⊔ C.subgroupOf L := by
    have hstep : ∀ x, x ∈ Subgroup.closure ((H : Set G) ∪ (C : Set G)) →
        ∀ (hxL : x ∈ L), (⟨x, hxL⟩ : L) ∈ H.subgroupOf L ⊔ C.subgroupOf L := by
      intro x hx
      refine Subgroup.closure_induction ?_ (fun _ => Subgroup.one_mem _) ?_ ?_ hx
      · rintro y (hyH | hyC) hyL
        · exact le_sup_left (b := C.subgroupOf L) hyH
        · exact le_sup_right (a := H.subgroupOf L) hyC
      · intro u v hu hv ihu ihv huvL
        have huL : u ∈ L := by change u ∈ H ⊔ C; rw [Subgroup.sup_eq_closure]; exact hu
        have hvL : v ∈ L := by change v ∈ H ⊔ C; rw [Subgroup.sup_eq_closure]; exact hv
        have : (⟨u * v, huvL⟩ : L) = ⟨u, huL⟩ * ⟨v, hvL⟩ := rfl
        rw [this]
        exact Subgroup.mul_mem _ (ihu huL) (ihv hvL)
      · intro u hu ihu huinvL
        have huL : u ∈ L := by change u ∈ H ⊔ C; rw [Subgroup.sup_eq_closure]; exact hu
        have : (⟨u⁻¹, huinvL⟩ : L) = (⟨u, huL⟩ : L)⁻¹ := rfl
        rw [this]
        exact Subgroup.inv_mem _ (ihu huL)
    exact hstep m.1 (by have := m.2; change m.1 ∈ H ⊔ C at this; rwa [Subgroup.sup_eq_closure] at this) m.2
  obtain ⟨hL, hhL, cL, hcL, hmc⟩ := mem_sup_of_normal_right hm_sup
  have hcM : cL ∈ M := by
    have : cL = hL⁻¹ * m := eq_inv_mul_of_mul_eq hmc
    rw [this]
    exact M.mul_mem (M.inv_mem (hHltM.le hhL)) hmM
  have hcH : cL.1 ∉ H := by
    intro hc_in_H
    apply hmH
    have : m.1 = hL.1 * cL.1 := congrArg Subtype.val hmc.symm
    change m.1 ∈ H
    rw [this]
    exact H.mul_mem hhL hc_in_H
  -- Now set `c = cL.1 ∈ C`, `E = (K ⊓ C) ⊔ zpowers c`!
  let c : G := cL.1
  have hcC : c ∈ C := hcL
  let ZK : Subgroup G := K ⊓ C
  let E : Subgroup G := ZK ⊔ Subgroup.zpowers c
  have hE_le_C : E ≤ C := sup_le inf_le_right (Subgroup.zpowers_le.mpr hcC)
  have hE_comm : ∀ x y : E, x * y = y * x := by
    have hZKc : ZK ≤ Subgroup.centralizer ({c} : Set G) := fun z ⟨hzK, _⟩ _ hzc => by
      rw [Set.mem_singleton_iff] at hzc; subst hzc; exact (hcC z hzK).symm
    have hcc : Subgroup.zpowers c ≤ Subgroup.centralizer ({c} : Set G) := by
      rw [Subgroup.zpowers_le]; intro _ hz; rw [Set.mem_singleton_iff] at hz; subst hz; rfl
    have hEc : E ≤ Subgroup.centralizer ({c} : Set G) := sup_le hZKc hcc
    have hsub : E ≤ Subgroup.centralizer (E : Set G) := by
      refine sup_le ?_ ?_
      · intro z ⟨hzK, _⟩ y hy
        exact (hE_le_C hy z hzK).symm
      · rw [Subgroup.zpowers_le]
        intro y hy
        exact (hEc hy c rfl).symm
    intro x y
    exact Subtype.ext (hsub y.2 x.1 x.2)
  let : CommGroup E := { (inferInstance : Group E) with mul_comm := hE_comm }
  have hE_nil : Group.IsNilpotent E := inferInstance
  have hcomm_Hc : ∀ h ∈ H, h * c * h⁻¹ * c⁻¹ ∈ ZK := by
    intro h hh
    have h1 : h * c * h⁻¹ * c⁻¹ ∈ H := by
      have hL_in_M : (⟨h, le_sup_left (b := C) hh⟩ : L) ∈ M := hHltM.le hh
      have hconj := hHM_norm.conj_mem ⟨⟨h, le_sup_left (b := C) hh⟩, hL_in_M⟩ hh ⟨cL, hcM⟩
      have hinv : c * h⁻¹ * c⁻¹ ∈ H := by
        have := hHM_norm.conj_mem ⟨⟨h⁻¹, le_sup_left (b := C) (H.inv_mem hh)⟩,
          hHltM.le (H.inv_mem hh)⟩ (H.inv_mem hh) ⟨cL, hcM⟩
        exact this
      have heq : h * c * h⁻¹ * c⁻¹ = h * (c * h⁻¹ * c⁻¹) := by group
      rw [heq]; exact H.mul_mem hh hinv
    have h2 : h * c * h⁻¹ * c⁻¹ ∈ C :=
      C.mul_mem ((hHC_norm hh c).mp hcC) (C.inv_mem hcC)
    exact ⟨hC_inf ⟨h2, h1⟩, h2⟩
  have hH_ZK : H ≤ Subgroup.normalizer (ZK : Set G) := by
    intro h hh x
    constructor
    · intro ⟨hxK, hxC⟩; exact ⟨(hHK hh x).mp hxK, (hHC_norm hh x).mp hxC⟩
    · intro ⟨hxK, hxC⟩; exact ⟨(hHK hh x).mpr hxK, (hHC_norm hh x).mpr hxC⟩
  have hHE : H ≤ Subgroup.normalizer (E : Set G) := by
    have haux : ∀ (u : G) (hu : u ∈ H) (y : G), y ∈ E → u * y * u⁻¹ ∈ E := by
      intro u hu y hy
      have hy' : y ∈ ZK ⊔ Subgroup.zpowers c := hy
      rw [Subgroup.sup_eq_closure] at hy'
      refine Subgroup.closure_induction ?_ (by simp)
        (fun x₁ x₂ _ _ ih₁ ih₂ => by
          have : u * (x₁ * x₂) * u⁻¹ = (u * x₁ * u⁻¹) * (u * x₂ * u⁻¹) := by group
          rw [this]; exact E.mul_mem ih₁ ih₂)
        (fun x _ ih => by
          have : u * x⁻¹ * u⁻¹ = (u * x * u⁻¹)⁻¹ := by group
          rw [this]; exact E.inv_mem ih) hy'
      rintro x (hx | hx)
      · exact le_sup_left (b := Subgroup.zpowers c) ((hH_ZK hu x).mp hx)
      · rcases hx with ⟨m, rfl⟩
        have h1 : u * c ^ m * u⁻¹ = (u * c * u⁻¹) ^ m := by simp
        rw [h1]
        have huc : u * c * u⁻¹ ∈ E := by
          have : u * c * u⁻¹ = (u * c * u⁻¹ * c⁻¹) * c := by group
          rw [this]
          exact E.mul_mem (le_sup_left (b := Subgroup.zpowers c) (hcomm_Hc u hu))
            (le_sup_right (a := ZK) (Subgroup.mem_zpowers c))
        exact E.zpow_mem huc m
    intro h hh x
    constructor
    · exact haux h hh x
    · intro hhx
      have h1 := haux h⁻¹ (H.inv_mem hh) (h * x * h⁻¹) hhx
      have hsimp : h⁻¹ * (h * x * h⁻¹) * (h⁻¹)⁻¹ = x := by group
      rwa [hsimp] at h1
  have hHcomm_E : ∀ h ∈ H, ∀ e ∈ E, h * e * h⁻¹ * e⁻¹ ∈ ZK := by
    intro h hh e he
    have he' : e ∈ ZK ⊔ Subgroup.zpowers c := he
    rw [Subgroup.sup_eq_closure] at he'
    refine Subgroup.closure_induction ?_ (by simp) ?_ ?_ he'
    · rintro x (hx | hx)
      · exact ZK.mul_mem ((hH_ZK hh x).mp hx) (ZK.inv_mem hx)
      · rcases hx with ⟨m, rfl⟩
        have huc : h * c * h⁻¹ * c⁻¹ ∈ ZK := hcomm_Hc h hh
        have hcomm_cz : ∀ z ∈ ZK, c * z = z * c := fun z ⟨hzK, _⟩ => (hcC z hzK).symm
        -- By `E` commutative and `u * c * u⁻¹ = z * c`, `(u * c * u⁻¹)^m * c^(-m) = z^m ∈ ZK`!
        let z := h * c * h⁻¹ * c⁻¹
        have huc_eq : h * c * h⁻¹ = z * c := by dsimp [z]; group
        have h1 : h * c ^ m * h⁻¹ = (z * c) ^ m := by
          rw [← huc_eq]; simp
        have h2 : (z * c) ^ m = z ^ m * c ^ m :=
          Commute.mul_zpow (hcomm_cz z huc).symm m
        rw [h1, h2]
        have h3 : z ^ m * c ^ m * (c ^ m)⁻¹ = z ^ m := by group
        rw [h3]; exact ZK.zpow_mem huc m
    · intro x₁ x₂ hx₁ hx₂ ih₁ ih₂
      have hx₁E : x₁ ∈ E := by change x₁ ∈ ZK ⊔ Subgroup.zpowers c; rw [Subgroup.sup_eq_closure]; exact hx₁
      have hx₂E : x₂ ∈ E := by change x₂ ∈ ZK ⊔ Subgroup.zpowers c; rw [Subgroup.sup_eq_closure]; exact hx₂
      let a₁ : E := ⟨h * x₁ * h⁻¹, (hHE hh x₁).mp hx₁E⟩
      let a₂ : E := ⟨h * x₂ * h⁻¹, (hHE hh x₂).mp hx₂E⟩
      let b₁ : E := ⟨x₁, hx₁E⟩
      let b₂ : E := ⟨x₂, hx₂E⟩
      have heq : (a₁ * a₂) * (b₁ * b₂)⁻¹ = (a₁ * b₁⁻¹) * (a₂ * b₂⁻¹) := by
        rw [mul_inv]; ac_rfl
      have hval : h * (x₁ * x₂) * h⁻¹ * (x₁ * x₂)⁻¹ =
          (h * x₁ * h⁻¹ * x₁⁻¹) * (h * x₂ * h⁻¹ * x₂⁻¹) := by
        have hv := congrArg Subtype.val heq
        change (h * x₁ * h⁻¹ * (h * x₂ * h⁻¹)) * (x₁ * x₂)⁻¹ =
          (h * x₁ * h⁻¹ * x₁⁻¹) * (h * x₂ * h⁻¹ * x₂⁻¹) at hv
        have hl : h * (x₁ * x₂) * h⁻¹ * (x₁ * x₂)⁻¹ =
            (h * x₁ * h⁻¹ * (h * x₂ * h⁻¹)) * (x₁ * x₂)⁻¹ := by group
        rw [hl, hv]
      rw [hval]; exact ZK.mul_mem ih₁ ih₂
    · intro x hx ih
      have hxE : x ∈ E := by change x ∈ ZK ⊔ Subgroup.zpowers c; rw [Subgroup.sup_eq_closure]; exact hx
      let a₁ : E := ⟨h * x * h⁻¹, (hHE hh x).mp hxE⟩
      let b₁ : E := ⟨x, hxE⟩
      have heq : a₁⁻¹ * b₁ = (a₁ * b₁⁻¹)⁻¹ := by
        rw [mul_inv, inv_inv, mul_comm]
      have hval : h * x⁻¹ * h⁻¹ * (x⁻¹)⁻¹ = (h * x * h⁻¹ * x⁻¹)⁻¹ := by
        have hv := congrArg Subtype.val heq
        change (h * x * h⁻¹)⁻¹ * x = (h * x * h⁻¹ * x⁻¹)⁻¹ at hv
        have hl : h * x⁻¹ * h⁻¹ * (x⁻¹)⁻¹ = (h * x * h⁻¹)⁻¹ * x := by group
        rw [hl, hv]
      rw [hval]; exact ZK.inv_mem ih
  -- Show every Sylow `p`-subgroup of `E` lies in `ZK` via `p_group_le_of_central_quotient`!
  have hESylow : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p E),
      (P : Subgroup E) ≤ ZK.subgroupOf E := by
    intro p hp P
    let PG : Subgroup G := P.toSubgroup.map E.subtype
    have hPG_p : IsPGroup p PG := P.isPGroup'.map E.subtype
    have hPG_E : PG ≤ E := by rintro _ ⟨e, _, rfl⟩; exact e.2
    have hPG_K : PG ≤ Subgroup.centralizer (K : Set G) := fun x hx => hE_le_C (hPG_E hx)
    have hH_PG : H ≤ Subgroup.normalizer (PG : Set G) := by
      have : Subsingleton (Sylow p E) := sylow_subsingleton_of_normal P
      have hchar : P.toSubgroup.Characteristic := Sylow.characteristic_of_subsingleton P
      have haux : ∀ (u : G) (hu : u ∈ H) (y : G), y ∈ PG → u * y * u⁻¹ ∈ PG := by
        intro u hu y hy
        obtain ⟨e, heP, rfl⟩ := hy
        have hconjE : u * e.1 * u⁻¹ ∈ E := (hHE hu e.1).mp e.2
        refine ⟨⟨u * e.1 * u⁻¹, hconjE⟩, ?_, rfl⟩
        let aut : E ≃* E :=
          { toFun := fun x => ⟨u * x.1 * u⁻¹, (hHE hu x.1).mp x.2⟩
            invFun := fun x => ⟨u⁻¹ * x.1 * u, by
              have := (hHE (H.inv_mem hu) x.1).mp x.2; simpa using this⟩
            left_inv := fun x => by ext; change u⁻¹ * (u * x.1 * u⁻¹) * u = x.1; group
            right_inv := fun x => by ext; change u * (u⁻¹ * x.1 * u) * u⁻¹ = x.1; group
            map_mul' := fun x y => by
              ext; change u * (x.1 * y.1) * u⁻¹ = (u * x.1 * u⁻¹) * (u * y.1 * u⁻¹); group }
        rw [← (Subgroup.characteristic_iff_map_eq.mp hchar) aut]
        exact ⟨e, heP, rfl⟩
      intro h hh x
      constructor
      · exact haux h hh x
      · intro hhx
        have h1 := haux h⁻¹ (H.inv_mem hh) (h * x * h⁻¹) hhx
        have hsimp : h⁻¹ * (h * x * h⁻¹) * (h⁻¹)⁻¹ = x := by group
        rwa [hsimp] at h1
    let Z : Subgroup G := PG ⊓ ZK
    have hHZ : H ≤ Subgroup.normalizer (Z : Set G) := by
      intro h hh x
      constructor
      · intro ⟨hxP, hxZ⟩; exact ⟨(hH_PG hh x).mp hxP, (hH_ZK hh x).mp hxZ⟩
      · intro ⟨hxP, hxZ⟩; exact ⟨(hH_PG hh x).mpr hxP, (hH_ZK hh x).mpr hxZ⟩
    have hZc : Z ≤ Subgroup.centralizer (PG : Set G) := fun z ⟨hzP, _⟩ x hx =>
      congrArg Subtype.val (hE_comm ⟨x, hPG_E hx⟩ ⟨z, hPG_E hzP⟩)
    have hRcomm : ∀ h : H, QuotientGroup.mk (s := nilRes H) h ∈ pPrimeSubgroup (H ⧸ nilRes H) p →
        ∀ a ∈ PG, h.1 * a * h.1⁻¹ * a⁻¹ ∈ Z := by
      intro h _ a ha
      exact ⟨PG.mul_mem ((hH_PG h.2 a).mp ha) (PG.inv_mem ha), hHcomm_E h.1 h.2 a (hPG_E ha)⟩
    have hle := p_group_le_of_central_quotient H hCH PG Z hPG_p hH_PG hPG_K inf_le_left hZc hHZ hRcomm
    intro e he
    exact (hle ⟨e, he, rfl⟩).2
  have hE_top : ZK.subgroupOf E = ⊤ := eq_top_of_sylow_le (ZK.subgroupOf E) hESylow
  have hc_in_ZK : c ∈ ZK := by
    have : (⟨c, le_sup_right (a := ZK) (Subgroup.mem_zpowers c)⟩ : E) ∈ ZK.subgroupOf E := by
      rw [hE_top]; trivial
    exact this
  exact hcH (nilResSub_le H hc_in_ZK.1)

/-! ### Section 5: Quasisimple subnormal lemma & self-centralizing core of `N_G(K)` -/

lemma card_lt_of_lt {G : Type*} [Group G] [Finite G] {L : Subgroup G} (hL : L < ⊤) :
    Nat.card L < Nat.card G := by
  have hdvd : Nat.card L ∣ Nat.card G := Subgroup.card_subgroup_dvd_card L
  refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hdvd) ?_
  intro heq
  apply hL.ne
  rw [← Subgroup.index_eq_one]
  have hmul := Subgroup.card_mul_index L
  have hpos : 0 < Nat.card G := Nat.card_pos
  rw [heq] at hmul
  nlinarith

lemma quasisimple_le_or_commute_normal_aux :
    ∀ n : ℕ, ∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ n →
    ∀ (Q H : Subgroup G) [H.Normal],
      Q.IsSubnormal → ⁅Q, Q⁆ = Q →
      (∀ N : Subgroup G, N ≤ Q → (N.subgroupOf Q).Normal →
        N = Q ∨ N ≤ Subgroup.centralizer (Q : Set G)) →
      Q ≤ H ∨ Q ≤ Subgroup.centralizer (H : Set G) := by
  intro n
  induction n with
  | zero =>
    intro G _ _ hcard
    have : 0 < Nat.card G := Nat.card_pos
    omega
  | succ n ih =>
    intro G _ _ hcard Q H hHnorm hQsn hQperf hQquasi
    by_cases hQtop : Q = ⊤
    · subst hQtop
      have hHN : (H.subgroupOf (⊤ : Subgroup G)).Normal :=
        Subgroup.Normal.comap hHnorm (⊤ : Subgroup G).subtype
      rcases hQquasi H le_top hHN with rfl | hHcent
      · exact Or.inl le_rfl
      · exact Or.inr (fun q hq h hh => (hHcent hh q hq).symm)
    · obtain ⟨L, hLnorm, hQL, hLlt⟩ := Subgroup.IsSubnormal.exists_normal_and_le_and_lt_top_of_ne hQsn hQtop
      have hLcard : Nat.card L ≤ n := by
        have := card_lt_of_lt hLlt; omega
      have hQL_perf : ⁅Q.subgroupOf L, Q.subgroupOf L⁆ = Q.subgroupOf L := by
        refine le_antisymm (Subgroup.commutator_le_self _) ?_
        rintro ⟨x, hxL⟩ hxQ
        have hx : x ∈ ⁅Q, Q⁆ := by rw [hQperf]; exact hxQ
        have hmap : Subgroup.map L.subtype ⁅Q.subgroupOf L, Q.subgroupOf L⁆ = ⁅Q, Q⁆ := by
          rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hQL]
        rw [← hmap] at hx
        obtain ⟨y, hy, hyx⟩ := hx
        have : y = ⟨x, hxL⟩ := Subtype.ext hyx
        rwa [← this]
      have hQL_quasi : ∀ N : Subgroup L, N ≤ Q.subgroupOf L →
          (N.subgroupOf (Q.subgroupOf L)).Normal →
          N = Q.subgroupOf L ∨ N ≤ Subgroup.centralizer ((Q.subgroupOf L : Subgroup L) : Set L) := by
        intro N hNQ hNN
        let NG : Subgroup G := N.map L.subtype
        have hNG_Q : NG ≤ Q := by rintro _ ⟨x, hxN, rfl⟩; exact hNQ hxN
        have hNG_norm : (NG.subgroupOf Q).Normal := by
          constructor
          rintro ⟨x, hxQ⟩ hxN ⟨q, hqQ⟩
          obtain ⟨⟨y, hyL⟩, hyN, rfl⟩ := hxN
          have hres := hNN.conj_mem ⟨⟨y, hyL⟩, hNQ hyN⟩ hyN ⟨⟨q, hQL hqQ⟩, hqQ⟩
          exact ⟨⟨q * y * q⁻¹, L.mul_mem (L.mul_mem (hQL hqQ) hyL) (L.inv_mem (hQL hqQ))⟩, hres, rfl⟩
        rcases hQquasi NG hNG_Q hNG_norm with hEq | hCent
        · left
          refine le_antisymm hNQ (fun x hxQ => ?_)
          have hxNG : x.1 ∈ NG := hEq.symm ▸ hxQ
          obtain ⟨y, hyN, hyx⟩ := hxNG
          have : y = x := Subtype.ext hyx
          rwa [← this]
        · right
          intro x hxN q hqQ
          exact Subtype.ext (hCent ⟨x, hxN, rfl⟩ q.1 hqQ)
      have hHL_norm : (H.subgroupOf L).Normal := Subgroup.Normal.comap hHnorm L.subtype
      rcases ih L hLcard (Q.subgroupOf L) (H.subgroupOf L) hQsn.subgroupOf hQL_perf hQL_quasi with hle | hcent
      · left
        intro q hq
        exact hle (x := ⟨q, hQL hq⟩) hq
      · right
        have hQ_cent_HL : ∀ q ∈ Q, ∀ x ∈ H ⊓ L, x * q = q * x := fun q hq x ⟨hxH, hxL⟩ =>
          congrArg Subtype.val (hcent (x := ⟨q, hQL hq⟩) hq ⟨x, hxL⟩ hxH)
        intro q hq h hh
        -- For fixed `h ∈ H`, `ψ : Q →* (H ⊓ L)` sending `x ↦ h * x * h⁻¹ * x⁻¹` has abelian range,
        -- hence vanishes on `⁅Q, Q⁆ = Q`!
        have hcomm_mem : ∀ x ∈ Q, h * x * h⁻¹ * x⁻¹ ∈ H ⊓ L := by
          intro x hx
          refine ⟨?_, ?_⟩
          · have : h * (x * h⁻¹ * x⁻¹) ∈ H := H.mul_mem hh (hHnorm.conj_mem h⁻¹ (H.inv_mem hh) x)
            have heq : h * x * h⁻¹ * x⁻¹ = h * (x * h⁻¹ * x⁻¹) := by group
            rwa [heq]
          · exact L.mul_mem (hLnorm.conj_mem x (hQL hx) h) (L.inv_mem (hQL hx))
        let ψ : Q →* (H ⊓ L : Subgroup G) :=
          { toFun := fun x => ⟨h * x.1 * h⁻¹ * x.1⁻¹, hcomm_mem x.1 x.2⟩
            map_one' := by ext; simp
            map_mul' := fun x₁ x₂ => by
              ext
              change h * (x₁.1 * x₂.1) * h⁻¹ * (x₁.1 * x₂.1)⁻¹ =
                (h * x₁.1 * h⁻¹ * x₁.1⁻¹) * (h * x₂.1 * h⁻¹ * x₂.1⁻¹)
              have hc := hQ_cent_HL x₁.1 x₁.2 (h * x₂.1 * h⁻¹ * x₂.1⁻¹) (hcomm_mem x₂.1 x₂.2)
              calc h * (x₁.1 * x₂.1) * h⁻¹ * (x₁.1 * x₂.1)⁻¹
                  = (h * x₁.1 * h⁻¹ * x₁.1⁻¹) * (x₁.1 * (h * x₂.1 * h⁻¹ * x₂.1⁻¹) * x₁.1⁻¹) := by group
                _ = (h * x₁.1 * h⁻¹ * x₁.1⁻¹) * ((h * x₂.1 * h⁻¹ * x₂.1⁻¹) * x₁.1 * x₁.1⁻¹) := by rw [hc]
                _ = (h * x₁.1 * h⁻¹ * x₁.1⁻¹) * (h * x₂.1 * h⁻¹ * x₂.1⁻¹) := by group }
        have hψ_comm : ∀ x₁ x₂ : Q, ψ x₁ * ψ x₂ = ψ x₂ * ψ x₁ := by
          intro x₁ x₂
          ext
          change (h * x₁.1 * h⁻¹ * x₁.1⁻¹) * (h * x₂.1 * h⁻¹ * x₂.1⁻¹) =
            (h * x₂.1 * h⁻¹ * x₂.1⁻¹) * (h * x₁.1 * h⁻¹ * x₁.1⁻¹)
          set u := h * x₂.1 * h⁻¹ * x₂.1⁻¹
          have hu : u ∈ H ⊓ L := hcomm_mem x₂.1 x₂.2
          have hu_conj : h⁻¹ * u * h ∈ H ⊓ L :=
            ⟨by simpa using hHnorm.conj_mem u hu.1 h⁻¹, by simpa using hLnorm.conj_mem u hu.2 h⁻¹⟩
          have hc1 : u * x₁.1 = x₁.1 * u := hQ_cent_HL x₁.1 x₁.2 u hu
          have hc1_inv : u * x₁.1⁻¹ = x₁.1⁻¹ * u := by
            calc u * x₁.1⁻¹ = x₁.1⁻¹ * (x₁.1 * u) * x₁.1⁻¹ := by group
              _ = x₁.1⁻¹ * (u * x₁.1) * x₁.1⁻¹ := by rw [← hc1]
              _ = x₁.1⁻¹ * u := by group
          have hc2 : (h⁻¹ * u * h) * x₁.1 = x₁.1 * (h⁻¹ * u * h) :=
            hQ_cent_HL x₁.1 x₁.2 (h⁻¹ * u * h) hu_conj
          have hc2' : u * (h * x₁.1 * h⁻¹) = (h * x₁.1 * h⁻¹) * u := by
            calc u * (h * x₁.1 * h⁻¹) = h * ((h⁻¹ * u * h) * x₁.1) * h⁻¹ := by group
              _ = h * (x₁.1 * (h⁻¹ * u * h)) * h⁻¹ := by rw [hc2]
              _ = (h * x₁.1 * h⁻¹) * u := by group
          calc (h * x₁.1 * h⁻¹ * x₁.1⁻¹) * u
              = (h * x₁.1 * h⁻¹) * (x₁.1⁻¹ * u) := by group
            _ = (h * x₁.1 * h⁻¹) * (u * x₁.1⁻¹) := by rw [← hc1_inv]
            _ = ((h * x₁.1 * h⁻¹) * u) * x₁.1⁻¹ := by group
            _ = (u * (h * x₁.1 * h⁻¹)) * x₁.1⁻¹ := by rw [← hc2']
            _ = u * (h * x₁.1 * h⁻¹ * x₁.1⁻¹) := by group
        have hψ_one : ∀ x : Q, ψ x = 1 := by
          have hcomm_ker : ⁅Q, Q⁆ ≤ ψ.ker.map Q.subtype := by
            rw [Subgroup.commutator_le]
            intro a ha b hb
            refine ⟨⟨a, ha⟩ * ⟨b, hb⟩ * ⟨a, ha⟩⁻¹ * ⟨b, hb⟩⁻¹, ?_, by simp [commutatorElement_def]⟩
            change ψ (⟨a, ha⟩ * ⟨b, hb⟩ * ⟨a, ha⟩⁻¹ * ⟨b, hb⟩⁻¹) = 1
            simp only [map_mul, map_inv]
            rw [hψ_comm ⟨a, ha⟩ ⟨b, hb⟩]; group
          intro x
          have hx : x.1 ∈ ψ.ker.map Q.subtype := hcomm_ker (hQperf.symm ▸ x.2)
          obtain ⟨y, hy, hyx⟩ := hx
          have : y = x := Subtype.ext hyx
          exact this ▸ hy
        have hval : h * q * h⁻¹ * q⁻¹ = 1 := congrArg Subtype.val (hψ_one ⟨q, hq⟩)
        have := congrArg (· * (q * h)) hval
        simpa [mul_assoc] using this

lemma quasisimple_le_or_commute {G : Type*} [Group G] [Finite G] (Q H : Subgroup G)
    (hQsn : Q.IsSubnormal) (hQperf : ⁅Q, Q⁆ = Q)
    (hQquasi : ∀ N : Subgroup G, N ≤ Q → (N.subgroupOf Q).Normal →
      N = Q ∨ N ≤ Subgroup.centralizer (Q : Set G))
    (hHsn : H.IsSubnormal) :
    Q ≤ H ∨ Q ≤ Subgroup.centralizer (H : Set G) := by
  induction hHsn with
  | top => exact Or.inl le_top
  | step H M hHM hMsn hHN ih =>
    rcases ih with hQM | hQcentM
    · have hQM_perf : ⁅Q.subgroupOf M, Q.subgroupOf M⁆ = Q.subgroupOf M := by
        refine le_antisymm (Subgroup.commutator_le_self _) ?_
        rintro ⟨x, hxM⟩ hxQ
        have hx : x ∈ ⁅Q, Q⁆ := hQperf.symm ▸ hxQ
        have hmap : Subgroup.map M.subtype ⁅Q.subgroupOf M, Q.subgroupOf M⁆ = ⁅Q, Q⁆ := by
          rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hQM]
        rw [← hmap] at hx
        obtain ⟨y, hy, hyx⟩ := hx
        have hyeq : y = ⟨x, hxM⟩ := Subtype.ext hyx
        rwa [← hyeq]
      have hQM_quasi : ∀ N : Subgroup M, N ≤ Q.subgroupOf M →
          (N.subgroupOf (Q.subgroupOf M)).Normal →
          N = Q.subgroupOf M ∨ N ≤ Subgroup.centralizer ((Q.subgroupOf M : Subgroup M) : Set M) := by
        intro N hNQ hNN
        let NG : Subgroup G := N.map M.subtype
        have hNG_Q : NG ≤ Q := by rintro _ ⟨x, hxN, rfl⟩; exact hNQ hxN
        have hNG_norm : (NG.subgroupOf Q).Normal := by
          constructor
          rintro ⟨x, hxQ⟩ hxN ⟨q, hqQ⟩
          obtain ⟨⟨y, hyM⟩, hyN, rfl⟩ := hxN
          have hres := hNN.conj_mem ⟨⟨y, hyM⟩, hNQ hyN⟩ hyN ⟨⟨q, hQM hqQ⟩, hqQ⟩
          exact ⟨⟨q * y * q⁻¹, M.mul_mem (M.mul_mem (hQM hqQ) hyM) (M.inv_mem (hQM hqQ))⟩, hres, rfl⟩
        rcases hQquasi NG hNG_Q hNG_norm with hEq | hCent
        · left
          refine le_antisymm hNQ (fun x hxQ => ?_)
          obtain ⟨y, hyN, hyx⟩ := hEq.symm ▸ hxQ
          exact (Subtype.ext hyx) ▸ hyN
        · right
          intro x hxN q hqQ
          exact Subtype.ext (hCent ⟨x, hxN, rfl⟩ q.1 hqQ)
      rcases quasisimple_le_or_commute_normal_aux (Nat.card M) M le_rfl
          (Q.subgroupOf M) (H.subgroupOf M) hQsn.subgroupOf hQM_perf hQM_quasi with hle | hcent
      · exact Or.inl (fun q hq => hle (x := ⟨q, hQM hq⟩) hq)
      · exact Or.inr (fun q hq h hh => congrArg Subtype.val (hcent (x := ⟨q, hQM hq⟩) hq ⟨h, hHM hh⟩ hh))
    · exact Or.inr (fun q hq h hh => hQcentM hq h (hHM hh))

lemma exists_minimal_nontrivial_normal {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (hAne : A ≠ ⊥) :
    ∃ M : Subgroup G, M.Normal ∧ M ≤ A ∧ M ≠ ⊥ ∧
      ∀ N : Subgroup G, N.Normal → N ≤ M → N = ⊥ ∨ N = M := by
  have step : ∀ n : ℕ, ∀ (B : Subgroup G), B.Normal → B ≤ A → B ≠ ⊥ → Nat.card B ≤ n →
      ∃ M : Subgroup G, M.Normal ∧ M ≤ A ∧ M ≠ ⊥ ∧
        ∀ N : Subgroup G, N.Normal → N ≤ M → N = ⊥ ∨ N = M := by
    intro n
    induction n with
    | zero =>
      intro B _ _ _ hcard
      have : 0 < Nat.card B := Nat.card_pos; omega
    | succ n ih =>
      intro B hBn hBA hBne hcard
      by_cases hmin : ∀ N : Subgroup G, N.Normal → N ≤ B → N = ⊥ ∨ N = B
      · exact ⟨B, hBn, hBA, hBne, hmin⟩
      · push Not at hmin
        obtain ⟨N, hNn, hNB, hNne, hNneB⟩ := hmin
        have hNlt : Nat.card N < Nat.card B := by
          have hsub : N.subgroupOf B < ⊤ := by
            refine lt_of_le_of_ne le_top ?_
            intro htop
            apply hNneB
            refine le_antisymm hNB (fun x hx => ?_)
            have : (⟨x, hx⟩ : B) ∈ N.subgroupOf B := by rw [htop]; trivial
            exact this
          have hlt := card_lt_of_lt hsub
          have heq : Nat.card (N.subgroupOf B) = Nat.card N :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNB).toEquiv
          rwa [heq] at hlt
        exact ih N hNn (hNB.trans hBA) hNne (by omega)
  exact step (Nat.card A) A inferInstance le_rfl hAne le_rfl

lemma minimal_normal_nonabelian_simple_factor {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [hAn : A.Normal] (hAne : A ≠ ⊥)
    (hAmin : ∀ N : Subgroup G, N.Normal → N ≤ A → N = ⊥ ∨ N = A)
    (hAnonab : ¬ ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) :
    ∃ S : Subgroup G, S ≤ A ∧ (S.subgroupOf A).Normal ∧ IsSimpleGroup S ∧
      (¬ ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) ∧
      (⨆ g : G, S.map (MulAut.conj g).toMonoidHom) = A := by
  have htop_ne : (⊤ : Subgroup A) ≠ ⊥ := by
    intro h
    apply hAne
    rw [eq_bot_iff]
    intro a ha
    have : (⟨a, ha⟩ : A) ∈ (⊥ : Subgroup A) := by rw [← h]; trivial
    exact congrArg Subtype.val this
  obtain ⟨S₀, hS₀n, _, hS₀ne, hS₀min⟩ :=
    exists_minimal_nontrivial_normal (⊤ : Subgroup A) htop_ne
  let S : Subgroup G := S₀.map A.subtype
  have hSA : S ≤ A := by rintro _ ⟨a, _, rfl⟩; exact a.2
  have hSne : S ≠ ⊥ := by
    intro h
    apply hS₀ne
    rw [eq_bot_iff]
    intro a ha
    have : a.1 ∈ S := ⟨a, ha, rfl⟩
    rw [h, Subgroup.mem_bot] at this
    exact Subtype.ext this
  have hS_norm_A : (S.subgroupOf A).Normal := by
    have : S.subgroupOf A = S₀ := by
      ext a
      change (∃ b ∈ S₀, b.1 = a.1) ↔ a ∈ S₀
      constructor
      · rintro ⟨b, hb, hba⟩; exact (Subtype.ext hba) ▸ hb
      · intro ha; exact ⟨a, ha, rfl⟩
    rwa [this]
  let T : G → Subgroup G := fun g => S.map (MulAut.conj g).toMonoidHom
  have hTA : ∀ g : G, T g ≤ A := by
    rintro g _ ⟨x, hxS, rfl⟩
    exact hAn.conj_mem x (hSA hxS) g
  have hT_norm_A : ∀ g : G, ((T g).subgroupOf A).Normal := by
    intro g
    constructor
    rintro ⟨x, hxA⟩ hxT ⟨a, haA⟩
    obtain ⟨s, hsS, hsx⟩ := hxT
    have hconj_a : g⁻¹ * a * g ∈ A := by simpa using hAn.conj_mem a haA g⁻¹
    have hconj_s : (g⁻¹ * a * g) * s * (g⁻¹ * a * g)⁻¹ ∈ S :=
      hS_norm_A.conj_mem ⟨s, hSA hsS⟩ hsS ⟨g⁻¹ * a * g, hconj_a⟩
    refine ⟨(g⁻¹ * a * g) * s * (g⁻¹ * a * g)⁻¹, hconj_s, ?_⟩
    have hsx' : g * s * g⁻¹ = x := hsx
    change g * ((g⁻¹ * a * g) * s * (g⁻¹ * a * g)⁻¹) * g⁻¹ = a * x * a⁻¹
    rw [← hsx']; group
  let B : Subgroup G := ⨆ g : G, T g
  have hBA : B ≤ A := iSup_le hTA
  have hBnorm : B.Normal := by
    constructor
    intro b hb g₀
    have hle : B.map (MulAut.conj g₀).toMonoidHom ≤ B := by
      rw [Subgroup.map_iSup]
      refine iSup_le fun g => ?_
      have heq : (T g).map (MulAut.conj g₀).toMonoidHom = T (g₀ * g) := by
        dsimp only [T]
        rw [Subgroup.map_map]
        congr 1
        ext x; simp [MulAut.conj_apply, mul_assoc]
      rw [heq]
      exact le_iSup T (g₀ * g)
    exact hle ⟨b, hb, rfl⟩
  have hBne : B ≠ ⊥ := by
    intro hB
    apply hSne
    rw [eq_bot_iff]
    intro s hs
    have h1 : s ∈ T 1 := ⟨s, hs, by simp⟩
    have : s ∈ B := le_iSup T 1 h1
    rwa [hB] at this
  have hBeqA : B = A := (hAmin B hBnorm hBA).resolve_left hBne
  -- For any `g : G`, `T g = S` or `T g ⊓ S = ⊥` (hence `T g` centralizes `S`)
  have hT_disj : ∀ g : G, T g = S ∨ ∀ x ∈ T g, ∀ y ∈ S, x * y = y * x := by
    intro g
    have hinf_norm : ((T g ⊓ S).subgroupOf A).Normal := by
      have : (T g ⊓ S).subgroupOf A = (T g).subgroupOf A ⊓ S.subgroupOf A := rfl
      rw [this]
      exact Subgroup.normal_inf_normal _ _
    have hinf_le : (T g ⊓ S).subgroupOf A ≤ S₀ := by
      intro a ⟨_, haS⟩
      obtain ⟨b, hb, hba⟩ := haS
      exact (Subtype.ext hba) ▸ hb
    rcases hS₀min _ hinf_norm hinf_le with hbot | htop
    · right
      intro x hxT y hyS
      have hcomm : x * y * x⁻¹ * y⁻¹ ∈ T g ⊓ S := by
        refine ⟨?_, ?_⟩
        · have : x * (y * x⁻¹ * y⁻¹) ∈ T g :=
            (T g).mul_mem hxT ((hT_norm_A g).conj_mem ⟨x⁻¹, (T g).inv_mem hxT |> hTA g⟩
              ((T g).inv_mem hxT) ⟨y, hSA hyS⟩)
          have heq : x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) := by group
          rwa [heq]
        · exact S.mul_mem (hS_norm_A.conj_mem ⟨y, hSA hyS⟩ hyS ⟨x, hTA g hxT⟩) (S.inv_mem hyS)
      have hmem : (⟨x * y * x⁻¹ * y⁻¹, hSA hcomm.2⟩ : A) ∈ (T g ⊓ S).subgroupOf A := hcomm
      rw [hbot, Subgroup.mem_bot] at hmem
      have h1 : x * y * x⁻¹ * y⁻¹ = 1 := congrArg Subtype.val hmem
      have := congrArg (· * (y * x)) h1
      simpa [mul_assoc] using this
    · left
      have hSle : S ≤ T g := by
        intro s hsS
        have hs0 : (⟨s, hSA hsS⟩ : A) ∈ S₀ := by
          have hsA : s ∈ A := hSA hsS
          obtain ⟨b, hb, hba⟩ := hsS
          have hbe : b = ⟨s, hsA⟩ := Subtype.ext hba
          exact hbe ▸ hb
        rw [← htop] at hs0
        exact hs0.1
      have hcard_eq : Nat.card (T g) = Nat.card S :=
        Nat.card_congr (Equiv.ofBijective (fun x : S => (⟨g * x.1 * g⁻¹, ⟨x.1, x.2, rfl⟩⟩ : T g))
          ⟨fun x y h => Subtype.ext (by
            have h1 : g * x.1 * g⁻¹ = g * y.1 * g⁻¹ := congrArg Subtype.val h
            have := congrArg (fun z => g⁻¹ * z * g) h1
            simpa [mul_assoc] using this),
           fun ⟨_, s, hs, h⟩ => ⟨⟨s, hs⟩, Subtype.ext h⟩⟩).symm
      have : Fintype S := Fintype.ofFinite S
      have : Fintype (T g) := Fintype.ofFinite (T g)
      have hfc : Fintype.card S = Fintype.card (T g) := by
        simpa only [Nat.card_eq_fintype_card] using hcard_eq.symm
      have hsurj := ((Fintype.bijective_iff_injective_and_card (Subgroup.inclusion hSle)).mpr
        ⟨Subgroup.inclusion_injective hSle, hfc⟩).2
      refine le_antisymm (fun x hx => ?_) hSle
      obtain ⟨⟨y, hy⟩, hyx⟩ := hsurj ⟨x, hx⟩
      have hxy : y = x := congrArg Subtype.val hyx
      exact hxy ▸ hy
  -- Prove `IsSimpleGroup S`
  have hS_nontriv : Nontrivial S := by
    have : ∃ s ∈ S, s ≠ 1 := by
      by_contra h
      push Not at h
      exact hSne (eq_bot_iff.mpr h)
    obtain ⟨s, hs, hsne⟩ := this
    exact ⟨⟨⟨s, hs⟩, 1, fun h => hsne (congrArg Subtype.val h)⟩⟩
  have hS_simple : IsSimpleGroup S := by
    refine ⟨fun N hNn => ?_⟩
    let NG : Subgroup G := N.map S.subtype
    have hNG_S : NG ≤ S := by rintro _ ⟨s, _, rfl⟩; exact s.2
    have hA_norm_NG : A ≤ Subgroup.normalizer (NG : Set G) := by
      rw [← hBeqA]
      refine iSup_le fun g => ?_
      rcases hT_disj g with hTeq | hTcent
      · rw [hTeq]
        intro s hsS x
        constructor
        · rintro ⟨a, haN, rfl⟩
          exact ⟨⟨s, hsS⟩ * a * ⟨s, hsS⟩⁻¹, hNn.conj_mem a haN ⟨s, hsS⟩, rfl⟩
        · rintro ⟨a, haN, haeq⟩
          have h1 := hNn.conj_mem a haN ⟨s, hsS⟩⁻¹
          refine ⟨⟨s, hsS⟩⁻¹ * a * ⟨s, hsS⟩, by simpa using h1, ?_⟩
          have hval : a.1 = s * x * s⁻¹ := haeq
          change s⁻¹ * a.1 * s = x
          rw [hval]; group
      · intro t ht x
        constructor
        · intro hx
          have hc := hTcent t ht x (hNG_S hx)
          have : t * x * t⁻¹ = x := by rw [hc]; group
          rwa [this]
        · intro htx
          have hc := hTcent t ht (t * x * t⁻¹) (hNG_S htx)
          have h1 : x = t⁻¹ * (t * x * t⁻¹) * t := by group
          have h2 : t⁻¹ * (t * x * t⁻¹) * t = t * x * t⁻¹ := by
            calc t⁻¹ * (t * x * t⁻¹) * t = t⁻¹ * ((t * x * t⁻¹) * t) := by group
              _ = t⁻¹ * (t * (t * x * t⁻¹)) := by rw [← hc]
              _ = t * x * t⁻¹ := by group
          rw [h1, h2]; exact htx
    have hNG_norm_A : (NG.subgroupOf A).Normal := by
      constructor
      rintro ⟨x, hxA⟩ hxNG ⟨a, haA⟩
      exact (hA_norm_NG haA x).mp hxNG
    have hNG_le_S0 : NG.subgroupOf A ≤ S₀ := by
      intro a ha
      obtain ⟨b, hb, hba⟩ := hNG_S ha
      exact (Subtype.ext hba) ▸ hb
    rcases hS₀min _ hNG_norm_A hNG_le_S0 with hbot | htop
    · left
      rw [eq_bot_iff]
      intro x hx
      have hxA : (⟨x.1, hSA x.2⟩ : A) ∈ NG.subgroupOf A := ⟨x, hx, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hxA
      have hval : x.1 = 1 := congrArg Subtype.val hxA
      exact Subtype.ext hval
    · right
      rw [eq_top_iff]
      intro x _
      have hx0 : (⟨x.1, hSA x.2⟩ : A) ∈ S₀ := by
        obtain ⟨b, hb, hba⟩ := x.2
        have hbe : b = ⟨x.1, hSA x.2⟩ := Subtype.ext hba
        exact hbe ▸ hb
      rw [← htop] at hx0
      obtain ⟨y, hyN, hyx⟩ := hx0
      exact (Subtype.ext hyx) ▸ hyN
  -- Prove `S` is non-abelian
  have hS_nonab : ¬ ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    intro hSab
    apply hAnonab
    have hT_ab : ∀ g₁ g₂ : G, ∀ x ∈ T g₁, ∀ y ∈ T g₂, x * y = y * x := by
      intro g₁ g₂ x hx₁ y hy₂
      have hx' : g₁⁻¹ * x * g₁ ∈ S := by
        obtain ⟨s, hs, rfl⟩ := hx₁; change g₁⁻¹ * (g₁ * s * g₁⁻¹) * g₁ ∈ S
        have : g₁⁻¹ * (g₁ * s * g₁⁻¹) * g₁ = s := by group
        rwa [this]
      have hy' : g₁⁻¹ * y * g₁ ∈ T (g₁⁻¹ * g₂) := by
        obtain ⟨s, hs, rfl⟩ := hy₂
        refine ⟨s, hs, ?_⟩
        change (g₁⁻¹ * g₂) * s * (g₁⁻¹ * g₂)⁻¹ = g₁⁻¹ * (g₂ * s * g₂⁻¹) * g₁
        group
      have hcomm' : (g₁⁻¹ * x * g₁) * (g₁⁻¹ * y * g₁) = (g₁⁻¹ * y * g₁) * (g₁⁻¹ * x * g₁) := by
        rcases hT_disj (g₁⁻¹ * g₂) with hEq | hCent
        · exact hSab _ hx' _ (hEq ▸ hy')
        · exact (hCent _ hy' _ hx').symm
      calc x * y = g₁ * ((g₁⁻¹ * x * g₁) * (g₁⁻¹ * y * g₁)) * g₁⁻¹ := by group
        _ = g₁ * ((g₁⁻¹ * y * g₁) * (g₁⁻¹ * x * g₁)) * g₁⁻¹ := by rw [hcomm']
        _ = y * x := by group
    have hA_le_cent : A ≤ Subgroup.centralizer (A : Set G) := by
      rw [← hBeqA]
      refine iSup_le fun g₁ => fun x hx₁ y hy => ?_
      have hB_le : B ≤ Subgroup.centralizer ({x} : Set G) := by
        refine iSup_le fun g₂ => fun z hz w hw => ?_
        rcases Set.mem_singleton_iff.mp hw with rfl
        exact (hT_ab g₁ g₂ w hx₁ z hz)
      exact (hB_le hy x rfl).symm
    intro x hx y hy
    exact (hA_le_cent hy x hx)
  exact ⟨S, hSA, hS_norm_A, hS_simple, hS_nonab, hBeqA⟩

lemma commutator_eq_of_sup_central {G : Type*} [Group G] (Q Z : Subgroup G)
    (hZ : Z ≤ Subgroup.centralizer ((Q ⊔ Z : Subgroup G) : Set G)) :
    ⁅Q ⊔ Z, Q ⊔ Z⁆ = ⁅Q, Q⁆ := by
  refine le_antisymm ?_ (Subgroup.commutator_mono le_sup_left le_sup_left)
  have hZnorm : (Z.subgroupOf (Q ⊔ Z)).Normal := by
    constructor
    rintro ⟨z, _⟩ hz ⟨x, hx⟩
    have hc : x * z = z * x := hZ hz x hx
    change x * z * x⁻¹ ∈ Z
    have : x * z * x⁻¹ = z := by rw [hc]; group
    rwa [this]
  have hdecomp : ∀ x ∈ Q ⊔ Z, ∃ q ∈ Q, ∃ z ∈ Z, q * z = x := by
    intro x hx
    have hmem : (⟨x, hx⟩ : (Q ⊔ Z : Subgroup G)) ∈ Q.subgroupOf (Q ⊔ Z) ⊔ Z.subgroupOf (Q ⊔ Z) := by
      have hstep : ∀ y, y ∈ Subgroup.closure ((Q : Set G) ∪ (Z : Set G)) →
          ∀ (hy : y ∈ Q ⊔ Z),
            (⟨y, hy⟩ : (Q ⊔ Z : Subgroup G)) ∈ Q.subgroupOf (Q ⊔ Z) ⊔ Z.subgroupOf (Q ⊔ Z) := by
        intro y hy
        refine Subgroup.closure_induction ?_ (fun _ => Subgroup.one_mem _) ?_ ?_ hy
        · rintro w (hwQ | hwZ) hw
          · exact le_sup_left (b := Z.subgroupOf (Q ⊔ Z)) hwQ
          · exact le_sup_right (a := Q.subgroupOf (Q ⊔ Z)) hwZ
        · intro u v hu hv ihu ihv huv
          have hu' : u ∈ Q ⊔ Z := by rw [Subgroup.sup_eq_closure]; exact hu
          have hv' : v ∈ Q ⊔ Z := by rw [Subgroup.sup_eq_closure]; exact hv
          have : (⟨u * v, huv⟩ : (Q ⊔ Z : Subgroup G)) = ⟨u, hu'⟩ * ⟨v, hv'⟩ := rfl
          rw [this]; exact Subgroup.mul_mem _ (ihu hu') (ihv hv')
        · intro u hu ihu huinv
          have hu' : u ∈ Q ⊔ Z := by rw [Subgroup.sup_eq_closure]; exact hu
          have : (⟨u⁻¹, huinv⟩ : (Q ⊔ Z : Subgroup G)) = (⟨u, hu'⟩ : (Q ⊔ Z : Subgroup G))⁻¹ := rfl
          rw [this]; exact Subgroup.inv_mem _ (ihu hu')
      exact hstep x (by rwa [Subgroup.sup_eq_closure] at hx) hx
    obtain ⟨q, hq, z, hz, hqz⟩ := mem_sup_of_normal_right hmem
    exact ⟨q.1, hq, z.1, hz, congrArg Subtype.val hqz⟩
  rw [Subgroup.commutator_le]
  intro x hx y hy
  obtain ⟨q₁, hq₁, z₁, hz₁, rfl⟩ := hdecomp x hx
  obtain ⟨q₂, hq₂, z₂, hz₂, rfl⟩ := hdecomp y hy
  have hz₁_c : ∀ w ∈ Q ⊔ Z, w * z₁ = z₁ * w := fun w hw => hZ hz₁ w hw
  have hz₂_c : ∀ w ∈ Q ⊔ Z, w * z₂ = z₂ * w := fun w hw => hZ hz₂ w hw
  have h1 : (q₁ * z₁) * (q₂ * z₂) * (q₁ * z₁)⁻¹ * (q₂ * z₂)⁻¹ = q₁ * q₂ * q₁⁻¹ * q₂⁻¹ := by
    have hq₁Z : q₁ ∈ Q ⊔ Z := le_sup_left (b := Z) hq₁
    have hq₂Z : q₂ ∈ Q ⊔ Z := le_sup_left (b := Z) hq₂
    have hz₁Z : z₁ ∈ Q ⊔ Z := le_sup_right (a := Q) hz₁
    have hz₂Z : z₂ ∈ Q ⊔ Z := le_sup_right (a := Q) hz₂
    have c1 : q₂ * z₁ = z₁ * q₂ := hz₁_c q₂ hq₂Z
    have c2 : z₂ * z₁ = z₁ * z₂ := hz₁_c z₂ hz₂Z
    have c4 : q₁⁻¹ * z₂ = z₂ * q₁⁻¹ := hz₂_c q₁⁻¹ ((Q ⊔ Z).inv_mem hq₁Z)
    calc (q₁ * z₁) * (q₂ * z₂) * (q₁ * z₁)⁻¹ * (q₂ * z₂)⁻¹
        = q₁ * (z₁ * q₂) * z₂ * z₁⁻¹ * q₁⁻¹ * z₂⁻¹ * q₂⁻¹ := by group
      _ = q₁ * (q₂ * z₁) * z₂ * z₁⁻¹ * q₁⁻¹ * z₂⁻¹ * q₂⁻¹ := by rw [← c1]
      _ = q₁ * q₂ * (z₁ * z₂) * z₁⁻¹ * q₁⁻¹ * z₂⁻¹ * q₂⁻¹ := by group
      _ = q₁ * q₂ * (z₂ * z₁) * z₁⁻¹ * q₁⁻¹ * z₂⁻¹ * q₂⁻¹ := by rw [← c2]
      _ = q₁ * q₂ * (z₂ * q₁⁻¹) * z₂⁻¹ * q₂⁻¹ := by group
      _ = q₁ * q₂ * (q₁⁻¹ * z₂) * z₂⁻¹ * q₂⁻¹ := by rw [← c4]
      _ = q₁ * q₂ * q₁⁻¹ * q₂⁻¹ := by group
  rw [commutatorElement_def, h1, ← commutatorElement_def]
  exact Subgroup.commutator_mem_commutator hq₁ hq₂

lemma centralizer_normalCore_le {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hH : H.IsSubnormal) (hCH : Subgroup.centralizer (H : Set G) = ⊥) :
    let M := (Subgroup.normalizer (nilResSub H : Set G)).normalCore
    Subgroup.centralizer (M : Set G) ≤ M := by
  intro M
  let K := nilResSub H
  let C := Subgroup.centralizer (M : Set G)
  have hMnorm : M.Normal := Subgroup.normalCore_normal _
  have hMleN : M ≤ Subgroup.normalizer (K : Set G) := Subgroup.normalCore_le _
  have hCnorm : C.Normal := by
    constructor
    intro c hc g m hm
    have hgm : g⁻¹ * m * g ∈ M := by simpa using hMnorm.conj_mem m hm g⁻¹
    have h1 := hc (g⁻¹ * m * g) hgm
    calc m * (g * c * g⁻¹) = g * ((g⁻¹ * m * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * m * g)) * g⁻¹ := by rw [h1]
      _ = (g * c * g⁻¹) * m := by group
  by_contra hnot
  let Z : Subgroup G := C ⊓ M
  have hZnorm : Z.Normal := Subgroup.normal_inf_normal C M
  let GQ := G ⧸ Z
  let π := QuotientGroup.mk' Z
  let CQ : Subgroup GQ := C.map π
  have hCQnorm : CQ.Normal := Subgroup.Normal.map hCnorm π (QuotientGroup.mk'_surjective Z)
  have hCQne : CQ ≠ ⊥ := by
    intro hbot
    apply hnot
    intro c hc
    have h1 : π c ∈ CQ := ⟨c, hc, rfl⟩
    rw [hbot, Subgroup.mem_bot] at h1
    have h2 : c ∈ Z := (QuotientGroup.eq_one_iff c).mp h1
    exact h2.2
  obtain ⟨LQ, hLQnorm, hLQleCQ, hLQne, hLQmin⟩ :=
    exists_minimal_nontrivial_normal CQ hCQne
  let L : Subgroup G := LQ.comap π
  have hLnorm : L.Normal := Subgroup.Normal.comap hLQnorm π
  have hZleL : Z ≤ L := fun z hz => by
    change QuotientGroup.mk (s := Z) z ∈ LQ
    rw [(QuotientGroup.eq_one_iff z).mpr hz]
    exact LQ.one_mem
  have hLleC : L ≤ C := by
    intro x hx
    have hxCQ : π x ∈ CQ := hLQleCQ hx
    obtain ⟨c, hcC, hcx⟩ := hxCQ
    have hdiff : c⁻¹ * x ∈ Z := (QuotientGroup.eq).mp hcx
    have : x = c * (c⁻¹ * x) := by group
    rw [this]; exact C.mul_mem hcC hdiff.1
  have hLneZ : L ≠ Z := by
    intro hLZ
    apply hLQne
    rw [eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z q
    have hxL : x ∈ L := hq
    rw [hLZ] at hxL
    exact (QuotientGroup.eq_one_iff x).mpr hxL
  -- It suffices to show `L ≤ normalizer K`, for then `L ≤ M`, hence `L ≤ C ⊓ M = Z`, contradicting `hLneZ`!
  suffices hLleN : L ≤ Subgroup.normalizer (K : Set G) by
    have hLleM : L ≤ M := by
      intro x hx g
      have : g * x * g⁻¹ ∈ L := hLnorm.conj_mem x hx g
      exact hLleN this
    exact hLneZ (le_antisymm (fun x hx => ⟨hLleC hx, hLleM hx⟩) hZleL)
  by_cases hLQab : ∀ x ∈ LQ, ∀ y ∈ LQ, x * y = y * x
  · -- Case 1: `LQ` is abelian, so `L` is nilpotent (central extension of abelian `LQ` by `Z`)!
    have hLQ_comm : ∀ x y : LQ, x * y = y * x := fun x y => Subtype.ext (hLQab x.1 x.2 y.1 y.2)
    let : CommGroup LQ := { (inferInstance : Group LQ) with mul_comm := hLQ_comm }
    let φ : L →* LQ :=
      { toFun := fun x => ⟨π x.1, x.2⟩
        map_one' := by ext; exact map_one π
        map_mul' := fun x y => by ext; exact map_mul π x.1 y.1 }
    have hker : φ.ker ≤ Subgroup.center L := by
      intro x hx
      rw [Subgroup.mem_center_iff]
      intro y
      ext
      have hxZ : x.1 ∈ Z := (QuotientGroup.eq_one_iff x.1).mp (congrArg Subtype.val hx)
      exact (hLleC y.2 x.1 hxZ.2).symm
    have hLnil : Group.IsNilpotent L := Subgroup.isNilpotent_of_ker_le_center φ hker
    exact normal_nilpotent_le_normalizer_nilResSub H L hH
  · -- Case 2: `LQ` is non-abelian minimal normal!
    obtain ⟨SQ, hSQleLQ, hSQnorm, hSQsimp, hSQnonab, hSQgen⟩ :=
      minimal_normal_nonabelian_simple_factor LQ hLQne hLQmin hLQab
    -- Show every conjugate `TQ q = SQ.map (conj q)` pulls back to a subgroup `E ≤ normalizer K`!
    have hconj_le : ∀ q : GQ, (SQ.map (MulAut.conj q).toMonoidHom).comap π ≤
        Subgroup.normalizer (K : Set G) := by
      intro q
      let TQ : Subgroup GQ := SQ.map (MulAut.conj q).toMonoidHom
      let fTQ : SQ →* TQ :=
        { toFun := fun x => ⟨q * x.1 * q⁻¹, ⟨x.1, x.2, rfl⟩⟩
          map_one' := by ext; simp
          map_mul' := fun x y => by ext; change q * (x.1 * y.1) * q⁻¹ = (q * x.1 * q⁻¹) * (q * y.1 * q⁻¹); group }
      let eTQ : SQ ≃* TQ :=
        MulEquiv.ofBijective fTQ
          ⟨fun x y h => Subtype.ext (by
            have h1 : q * x.1 * q⁻¹ = q * y.1 * q⁻¹ := congrArg Subtype.val h
            have := congrArg (fun z => q⁻¹ * z * q) h1
            simpa [mul_assoc] using this),
           fun ⟨_, s, hs, h⟩ => ⟨⟨s, hs⟩, Subtype.ext h⟩⟩
      have : IsSimpleGroup SQ := hSQsimp
      have : Nontrivial TQ := eTQ.symm.toEquiv.nontrivial
      have hTQ_simp : IsSimpleGroup TQ := by
        refine ⟨fun N hNn => ?_⟩
        have hNc : (N.comap eTQ.toMonoidHom).Normal := Subgroup.Normal.comap hNn eTQ.toMonoidHom
        rcases hSQsimp.eq_bot_or_eq_top_of_normal _ hNc with hbot | htop
        · left
          rw [eq_bot_iff]
          intro t ht
          have h1 : eTQ.symm t ∈ N.comap eTQ.toMonoidHom := by simpa using ht
          rw [hbot, Subgroup.mem_bot] at h1
          have := congrArg eTQ h1
          simpa using this
        · right
          rw [eq_top_iff]
          intro t _
          have h1 : eTQ.symm t ∈ N.comap eTQ.toMonoidHom := by rw [htop]; trivial
          simpa using h1
      have hTQ_nonab : ¬ ∀ x ∈ TQ, ∀ y ∈ TQ, x * y = y * x := by
        intro hab
        apply hSQnonab
        intro x hx y hy
        have h1 := hab _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        have h2 : q * (x * y) * q⁻¹ = q * (y * x) * q⁻¹ := by
          calc q * (x * y) * q⁻¹ = (q * x * q⁻¹) * (q * y * q⁻¹) := by group
            _ = (q * y * q⁻¹) * (q * x * q⁻¹) := h1
            _ = q * (y * x) * q⁻¹ := by group
        have := congrArg (fun z => q⁻¹ * z * q) h2
        simpa [mul_assoc] using this
      have hTQ_le_LQ : TQ ≤ LQ := by
        rintro _ ⟨x, hx, rfl⟩; exact hLQnorm.conj_mem x (hSQleLQ hx) q
      have hTQ_norm_LQ : (TQ.subgroupOf LQ).Normal := by
        constructor
        rintro ⟨x, hxLQ⟩ hxTQ ⟨a, haLQ⟩
        obtain ⟨s, hsS, hsx⟩ := hxTQ
        have hconj_a : q⁻¹ * a * q ∈ LQ := by
          have := hLQnorm.conj_mem a haLQ q⁻¹
          rwa [inv_inv] at this
        have hconj_s : (q⁻¹ * a * q) * s * (q⁻¹ * a * q)⁻¹ ∈ SQ :=
          hSQnorm.conj_mem ⟨s, hSQleLQ hsS⟩ hsS ⟨q⁻¹ * a * q, hconj_a⟩
        refine ⟨(q⁻¹ * a * q) * s * (q⁻¹ * a * q)⁻¹, hconj_s, ?_⟩
        have hsx' : q * s * q⁻¹ = x := hsx
        change q * ((q⁻¹ * a * q) * s * (q⁻¹ * a * q)⁻¹) * q⁻¹ = a * x * a⁻¹
        rw [← hsx']
        have hinv : (q⁻¹ * a * q)⁻¹ = q⁻¹ * a⁻¹ * q := by
          dsimp only [GQ]
          rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
        rw [hinv]
        group
      let E : Subgroup G := TQ.comap π
      have hZE : Z ≤ E := fun z hz => by
        change QuotientGroup.mk (s := Z) z ∈ TQ
        rw [(QuotientGroup.eq_one_iff z).mpr hz]
        exact TQ.one_mem
      have hEL : E ≤ L := fun x hx => hTQ_le_LQ hx
      have hE_norm_L : (E.subgroupOf L).Normal := by
        constructor
        rintro ⟨x, hxL⟩ hxE ⟨y, hyL⟩
        change π (y * x * y⁻¹) ∈ TQ
        rw [map_mul, map_mul, map_inv]
        exact hTQ_norm_LQ.conj_mem ⟨π x, hxL⟩ hxE ⟨π y, hyL⟩
      have hEsn : E.IsSubnormal := Subgroup.IsSubnormal.step E L hEL hLnorm.isSubnormal hE_norm_L
      let Q : Subgroup G := ⁅E, E⁆
      have hQE : Q ≤ E := Subgroup.commutator_le_self E
      have hQ_norm_E : (Q.subgroupOf E).Normal := by
        constructor
        rintro ⟨x, hxE⟩ hxQ ⟨e, heE⟩
        have hmap : Subgroup.map (MulAut.conj e).toMonoidHom ⁅E, E⁆ = ⁅E, E⁆ := by
          rw [Subgroup.map_commutator]
          have hEconj : E.map (MulAut.conj e).toMonoidHom = E := by
            ext y
            constructor
            · rintro ⟨a, haE, rfl⟩; exact E.mul_mem (E.mul_mem heE haE) (E.inv_mem heE)
            · intro hyE
              refine ⟨e⁻¹ * y * e, E.mul_mem (E.mul_mem (E.inv_mem heE) hyE) heE, ?_⟩
              change e * (e⁻¹ * y * e) * e⁻¹ = y; group
          rw [hEconj]
        change e * x * e⁻¹ ∈ ⁅E, E⁆
        rw [← hmap]
        exact ⟨x, hxQ, rfl⟩
      have hQsn : Q.IsSubnormal := Subgroup.IsSubnormal.step Q E hQE hEsn hQ_norm_E
      -- `TQ` is non-abelian simple, so `⁅TQ, TQ⁆ = TQ`, hence `Q.map π = TQ` and `E = Q ⊔ Z`!
      have hTQ_perf : ⁅TQ, TQ⁆ = TQ := by
        have hcomm_le : ⁅TQ, TQ⁆ ≤ TQ := Subgroup.commutator_le_self TQ
        have hcomm_norm : (⁅TQ, TQ⁆.subgroupOf TQ).Normal := by
          constructor
          rintro ⟨x, hx⟩ hxC ⟨t, ht⟩
          have hmap : Subgroup.map (MulAut.conj t).toMonoidHom ⁅TQ, TQ⁆ = ⁅TQ, TQ⁆ := by
            rw [Subgroup.map_commutator]
            have hTconj : TQ.map (MulAut.conj t).toMonoidHom = TQ := by
              ext y; constructor
              · rintro ⟨a, ha, rfl⟩; exact TQ.mul_mem (TQ.mul_mem ht ha) (TQ.inv_mem ht)
              · intro hy; refine ⟨t⁻¹ * y * t, TQ.mul_mem (TQ.mul_mem (TQ.inv_mem ht) hy) ht, ?_⟩
                change t * (t⁻¹ * y * t) * t⁻¹ = y; group
            rw [hTconj]
          change t * x * t⁻¹ ∈ ⁅TQ, TQ⁆; rw [← hmap]; exact ⟨x, hxC, rfl⟩
        rcases hTQ_simp.eq_bot_or_eq_top_of_normal _ hcomm_norm with hbot | htop
        · exfalso
          apply hTQ_nonab
          intro x hx y hy
          have hc : x * y * x⁻¹ * y⁻¹ ∈ ⁅TQ, TQ⁆ := by
            rw [← commutatorElement_def]
            exact Subgroup.commutator_mem_commutator hx hy
          have hmem : (⟨x * y * x⁻¹ * y⁻¹, hcomm_le hc⟩ : TQ) ∈ ⁅TQ, TQ⁆.subgroupOf TQ := hc
          rw [hbot, Subgroup.mem_bot] at hmem
          have h1 : x * y * x⁻¹ * y⁻¹ = 1 := congrArg Subtype.val hmem
          have := congrArg (· * (y * x)) h1
          simpa [mul_assoc] using this
        · refine le_antisymm hcomm_le (fun t ht => ?_)
          have : (⟨t, ht⟩ : TQ) ∈ ⁅TQ, TQ⁆.subgroupOf TQ := by rw [htop]; trivial
          exact this
      have hQmap : Q.map π = TQ := by
        dsimp only [Q]
        rw [Subgroup.map_commutator]
        have hEmap : E.map π = TQ := by
          ext t; constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro ht; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z t; exact ⟨x, ht, rfl⟩
        rw [hEmap, hTQ_perf]
      have hEeqQZ : E = Q ⊔ Z := by
        refine le_antisymm ?_ (sup_le hQE hZE)
        intro e he
        have hpe : π e ∈ Q.map π := hQmap.symm ▸ he
        obtain ⟨x, hxQ, hxe⟩ := hpe
        have hdiff : x⁻¹ * e ∈ Z := (QuotientGroup.eq).mp hxe
        have : e = x * (x⁻¹ * e) := by group
        rw [this]
        exact Subgroup.mul_mem _ (le_sup_left (b := Z) hxQ) (le_sup_right (a := Q) hdiff)
      have hZ_cent_E : Z ≤ Subgroup.centralizer (E : Set G) := fun z hz e he =>
        (hLleC (hEL he) z hz.2).symm
      have hQperf : ⁅Q, Q⁆ = Q := by
        have h1 := commutator_eq_of_sup_central Q Z (hEeqQZ ▸ hZ_cent_E)
        rw [← hEeqQZ] at h1
        exact h1.symm
      have hQquasi : ∀ N : Subgroup G, N ≤ Q → (N.subgroupOf Q).Normal →
          N = Q ∨ N ≤ Subgroup.centralizer (Q : Set G) := by
        intro N hNQ hNN
        have hNE_norm : (N.subgroupOf E).Normal := by
          constructor
          rintro ⟨x, hxE⟩ hxN ⟨e, heE⟩
          -- `e ∈ E = Q ⊔ Z` and `Z` centralizes `E`, so `e * x * e⁻¹ = q * x * q⁻¹ ∈ N`
          have hpe : π e ∈ Q.map π := hQmap.symm ▸ heE
          obtain ⟨q₀, hq₀Q, hq₀e⟩ := hpe
          have hz : q₀⁻¹ * e ∈ Z := (QuotientGroup.eq).mp hq₀e
          have hcomm : x * (q₀⁻¹ * e) = (q₀⁻¹ * e) * x := hZ_cent_E hz x (hQE (hNQ hxN))
          have hconj_eq : e * x * e⁻¹ = q₀ * x * q₀⁻¹ := by
            calc e * x * e⁻¹ = q₀ * ((q₀⁻¹ * e) * x) * (q₀⁻¹ * e)⁻¹ * q₀⁻¹ := by group
              _ = q₀ * (x * (q₀⁻¹ * e)) * (q₀⁻¹ * e)⁻¹ * q₀⁻¹ := by rw [← hcomm]
              _ = q₀ * x * q₀⁻¹ := by group
          change e * x * e⁻¹ ∈ N
          rw [hconj_eq]
          exact hNN.conj_mem ⟨x, hNQ hxN⟩ hxN ⟨q₀, hq₀Q⟩
        have hNmap_le : N.map π ≤ TQ := by
          rintro _ ⟨x, hxN, rfl⟩; exact hQE (hNQ hxN)
        have hNmap_norm : ((N.map π).subgroupOf TQ).Normal := by
          constructor
          rintro ⟨t, ht⟩ ⟨x, hxN, rfl⟩ ⟨u, hu⟩
          obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective Z u
          have heE : e ∈ E := hu
          refine ⟨e * x * e⁻¹, hNE_norm.conj_mem ⟨x, hQE (hNQ hxN)⟩ hxN ⟨e, heE⟩, ?_⟩
          simp only [map_mul, map_inv]
          rfl
        rcases hTQ_simp.eq_bot_or_eq_top_of_normal _ hNmap_norm with hbot | htop
        · right
          intro x hxN y hyQ
          have hx_map : (⟨π x, hNmap_le ⟨x, hxN, rfl⟩⟩ : TQ) ∈ (N.map π).subgroupOf TQ := ⟨x, hxN, rfl⟩
          rw [hbot, Subgroup.mem_bot] at hx_map
          have hxZ : x ∈ Z := (QuotientGroup.eq_one_iff x).mp (congrArg Subtype.val hx_map)
          exact hZ_cent_E hxZ y (hQE hyQ)
        · left
          have hNmap_eq : N.map π = TQ := by
            refine le_antisymm hNmap_le (fun t ht => ?_)
            have : (⟨t, ht⟩ : TQ) ∈ (N.map π).subgroupOf TQ := by rw [htop]; trivial
            exact this
          have hEeqNZ : E = N ⊔ Z := by
            refine le_antisymm ?_ (sup_le (hNQ.trans hQE) hZE)
            intro e he
            have heTQ : π e ∈ N.map π := hNmap_eq.symm ▸ he
            obtain ⟨x, hxN, hxe⟩ := heTQ
            have hdiff : x⁻¹ * e ∈ Z := (QuotientGroup.eq).mp hxe
            have : e = x * (x⁻¹ * e) := by group
            rw [this]
            exact Subgroup.mul_mem _ (le_sup_left (b := Z) hxN) (le_sup_right (a := N) hdiff)
          have hcomm_eq := commutator_eq_of_sup_central N Z (hEeqNZ ▸ hZ_cent_E)
          rw [← hEeqNZ] at hcomm_eq
          refine le_antisymm hNQ ?_
          change ⁅E, E⁆ ≤ N
          rw [hcomm_eq]
          exact Subgroup.commutator_le_self N
      have hQne : Q ≠ ⊥ := by
        intro hbot
        apply hTQ_nonab
        intro x hx y hy
        rw [← hQmap, hbot, Subgroup.map_bot] at hx hy
        rw [Subgroup.mem_bot] at hx hy; subst hx; subst hy; rfl
      rcases quasisimple_le_or_commute Q H hQsn hQperf hQquasi hH with hQH | hQcentH
      · -- Show `Q ≤ K = nilResSub H`!
        have hQK : Q ≤ K := by
          have hinf_norm : ((Q ⊓ K).subgroupOf Q).Normal := by
            have hKH_norm : (K.subgroupOf H).Normal :=
              nilResSub_normal_of_normal le_rfl ((Subgroup.subgroupOf_self H) ▸ Subgroup.normal_top)
            constructor
            rintro ⟨x, hxQ⟩ ⟨hxQ', hxK⟩ ⟨q₀, hq₀Q⟩
            exact ⟨Q.mul_mem (Q.mul_mem hq₀Q hxQ') (Q.inv_mem hq₀Q),
              hKH_norm.conj_mem ⟨x, hQH hxQ'⟩ hxK ⟨q₀, hQH hq₀Q⟩⟩
          rcases hQquasi (Q ⊓ K) inf_le_left hinf_norm with hEq | hCent
          · exact hEq ▸ inf_le_right
          · exfalso
            -- `Q → H ⧸ nilRes H` has kernel `Q ⊓ K ≤ center Q`, so `Q` is nilpotent, hence `TQ` is nilpotent simple, hence abelian!
            let φQ : Q →* (H ⧸ nilRes H) :=
              { toFun := fun x => QuotientGroup.mk ⟨x.1, hQH x.2⟩
                map_one' := rfl
                map_mul' := fun _ _ => rfl }
            have hkerQ : φQ.ker ≤ Subgroup.center Q := by
              intro x hx
              rw [Subgroup.mem_center_iff]
              intro y
              ext
              have hxK : x.1 ∈ K := by
                change QuotientGroup.mk (s := nilRes H) ⟨x.1, hQH x.2⟩ = 1 at hx
                rw [QuotientGroup.eq_one_iff] at hx
                exact ⟨⟨x.1, hQH x.2⟩, hx, rfl⟩
              exact (hCent ⟨x.2, hxK⟩ y.1 y.2)
            have hQnil : Group.IsNilpotent Q := Subgroup.isNilpotent_of_ker_le_center φQ hkerQ
            let ψQ : Q →* TQ :=
              { toFun := fun x => ⟨π x.1, hQmap ▸ ⟨x.1, x.2, rfl⟩⟩
                map_one' := by ext; exact map_one π
                map_mul' := fun x y => by ext; exact map_mul π x.1 y.1 }
            have hψQ_surj : Function.Surjective ψQ := by
              rintro ⟨t, ht⟩
              obtain ⟨x, hxQ, rfl⟩ := hQmap.symm ▸ ht
              exact ⟨⟨x, hxQ⟩, rfl⟩
            have hTQnil : Group.IsNilpotent TQ := Group.nilpotent_of_surjective ψQ hψQ_surj
            have hTQ_comm : ∀ u v : TQ, u * v = v * u := by
              have hcl : Group.nilpotencyClass TQ ≤ 1 :=
                Group.nilpotencyClass_le_one_of_isSimple_of_isNilpotent
              have hbot : _root_.commutator TQ = ⊥ := by
                rw [← Subgroup.top_lowerCentralSeries_one]
                exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hcl
              intro u v
              have hc : u * v * u⁻¹ * v⁻¹ ∈ _root_.commutator TQ := by
                rw [_root_.commutator_def, ← commutatorElement_def]
                exact Subgroup.commutator_mem_commutator trivial trivial
              rw [hbot, Subgroup.mem_bot] at hc
              calc u * v = u * v * u⁻¹ * v⁻¹ * (v * u) := by group
                _ = 1 * (v * u) := by rw [hc]
                _ = v * u := one_mul _
            exact hTQ_nonab (fun x hx y hy => congrArg Subtype.val (hTQ_comm ⟨x, hx⟩ ⟨y, hy⟩))
        change E ≤ Subgroup.normalizer (K : Set G)
        rw [hEeqQZ]
        exact sup_le (hQK.trans Subgroup.le_normalizer) (inf_le_right.trans hMleN)
      · exfalso
        rw [hCH] at hQcentH
        exact hQne (le_bot_iff.mp hQcentH)
    -- Since `LQ = ⨆ q, SQ.map (conj q)`, `L ≤ ⨆ q, comap π (TQ q) ≤ normalizer K`!
    intro x hxL
    have hpx : π x ∈ ⨆ q : GQ, SQ.map (MulAut.conj q).toMonoidHom := hSQgen.symm ▸ hxL
    rw [Subgroup.iSup_eq_closure] at hpx
    have hstep : ∀ y, y ∈ Subgroup.closure (⋃ q : GQ, (SQ.map (MulAut.conj q).toMonoidHom : Set GQ)) →
        ∀ a : G, π a = y → a ∈ Subgroup.normalizer (K : Set G) := by
      intro y hy
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hy
      · rintro y hy a rfl
        rw [Set.mem_iUnion] at hy
        obtain ⟨q, hq⟩ := hy
        exact hconj_le q hq
      · intro a ha
        have haZ : a ∈ Z := (QuotientGroup.eq_one_iff a).mp ha
        exact hMleN haZ.2
      · intro y₁ y₂ _ _ ih₁ ih₂ a ha
        obtain ⟨a₁, rfl⟩ := QuotientGroup.mk'_surjective Z y₁
        obtain ⟨a₂, rfl⟩ := QuotientGroup.mk'_surjective Z y₂
        have ha_eq : π a = π (a₁ * a₂) := by rw [map_mul]; exact ha
        have hdiff : (a₁ * a₂)⁻¹ * a ∈ Z := (QuotientGroup.eq).mp ha_eq.symm
        have : a = a₁ * a₂ * ((a₁ * a₂)⁻¹ * a) := by group
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (ih₁ a₁ rfl) (ih₂ a₂ rfl)) (hMleN hdiff.2)
      · intro y _ ih a ha
        obtain ⟨a₁, rfl⟩ := QuotientGroup.mk'_surjective Z y
        have ha_eq : π a = π a₁⁻¹ := by rw [map_inv]; exact ha
        have hdiff : (a₁⁻¹)⁻¹ * a ∈ Z := (QuotientGroup.eq).mp ha_eq.symm
        have : a = a₁⁻¹ * ((a₁⁻¹)⁻¹ * a) := by group
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (ih a₁ rfl)) (hMleN hdiff.2)
    have hpx' : π x ∈ Subgroup.closure (⋃ q : GQ, (SQ.map (MulAut.conj q).toMonoidHom : Set GQ)) := by
      convert hpx using 1
    exact hstep (π x) hpx' x rfl

/-! ### Section 6: Main theorem -/

lemma upper_bound (G : Type) [Group G] [Finite G] (H : Subgroup G)
    (hH : H.IsSubnormal) (hCH : Subgroup.centralizer (H : Set G) = ⊥) :
    Nat.card G ≤ wielandtBound (Nat.card H) := by
  let K := nilResSub H
  let N := Subgroup.normalizer (K : Set G)
  let M := N.normalCore
  have hCK : Subgroup.centralizer (K : Set G) ≤ K := centralizer_nilResSub_le H hH hCH
  have hN_card : Nat.card N ≤ wielandtStep (Nat.card K) :=
    card_le_wielandtStep_of_le_normalizer N K le_rfl (inf_le_left.trans hCK)
  have hK_le_H : Nat.card K ≤ Nat.card H :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le (nilResSub_le H))
  have hM_le_N : Nat.card M ≤ Nat.card N :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le (Subgroup.normalCore_le N))
  have hM_card : Nat.card M ≤ wielandtStep (Nat.card H) :=
    hM_le_N.trans (hN_card.trans (wielandtStep_mono hK_le_H))
  have hCM : Subgroup.centralizer (M : Set G) ≤ M := centralizer_normalCore_le H hH hCH
  have hMnorm : M.Normal := Subgroup.normalCore_normal N
  have htop_norm : (⊤ : Subgroup G) ≤ Subgroup.normalizer (M : Set G) := by
    intro g _ x
    constructor
    · intro hx; exact hMnorm.conj_mem x hx g
    · intro hgx; have := hMnorm.conj_mem (g * x * g⁻¹) hgx g⁻¹; simpa [mul_assoc] using this
  have hG_card : Nat.card G ≤ wielandtStep (Nat.card M) := by
    have h1 := card_le_wielandtStep_of_le_normalizer ⊤ M htop_norm (inf_le_left.trans hCM)
    rwa [Subgroup.card_top] at h1
  exact hG_card.trans (wielandtStep_mono hM_card)

end OMA.P_mo_261940

theorem OMA.solution : type_of% @OMA.S_mo_261940.main :=
  ⟨OMA.P_mo_261940.upper_bound, OMA.P_mo_261940.lower_bound⟩
