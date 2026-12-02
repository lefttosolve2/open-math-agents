import OMAStatements.S_mo_46984

namespace OMA
namespace S_mo_46984_Proof

open OMA.S_mo_46984

section Helpers

lemma card_lt_card_of_lt_top {G : Type*} [Group G] [Finite G] {M : Subgroup G} (hM : M < ⊤) :
    Nat.card M < Nat.card G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hne : ∃ g : G, g ∉ M := by
    by_contra h
    push Not at h
    exact hM.ne (eq_top_iff.2 fun g _ => h g)
  obtain ⟨g, hg⟩ := hne
  have hsub : (Finset.univ.filter fun x : G => x ∈ M) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro heq
    have : g ∈ Finset.univ.filter (fun x : G => x ∈ M) := by rw [heq]; exact Finset.mem_univ g
    exact hg (Finset.mem_filter.1 this).2
  have hcardM : Fintype.card M = (Finset.univ.filter fun x : G => x ∈ M).card := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact
      { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.1 hx).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hcardM]
  exact Finset.card_lt_card hsub

lemma normal_sup {G : Type*} [Group G] {A B : Subgroup G} (hA : A.Normal) (hB : B.Normal) :
    (A ⊔ B).Normal := by
  constructor
  intro n hn g
  let N : Subgroup G :=
    { carrier := {y | g * y * g⁻¹ ∈ A ⊔ B ∧ g⁻¹ * y * g ∈ A ⊔ B}
      one_mem' := by simp
      mul_mem' := fun {u v} hu hv => by
        refine ⟨?_, ?_⟩
        · have heq : g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹) := by group
          rw [heq]
          exact (A ⊔ B).mul_mem hu.1 hv.1
        · have heq : g⁻¹ * (u * v) * g = (g⁻¹ * u * g) * (g⁻¹ * v * g) := by group
          rw [heq]
          exact (A ⊔ B).mul_mem hu.2 hv.2
      inv_mem' := fun {u} hu => by
        refine ⟨?_, ?_⟩
        · have heq : g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹ := by group
          rw [heq]
          exact (A ⊔ B).inv_mem hu.1
        · have heq : g⁻¹ * u⁻¹ * g = (g⁻¹ * u * g)⁻¹ := by group
          rw [heq]
          exact (A ⊔ B).inv_mem hu.2 }
  have hle : A ⊔ B ≤ N := sup_le
    (fun a ha => ⟨Subgroup.mem_sup_left (hA.conj_mem a ha g),
      Subgroup.mem_sup_left (by simpa [inv_inv] using hA.conj_mem a ha g⁻¹)⟩)
    (fun b hb => ⟨Subgroup.mem_sup_right (hB.conj_mem b hb g),
      Subgroup.mem_sup_right (by simpa [inv_inv] using hB.conj_mem b hb g⁻¹)⟩)
  exact (hle hn).1

lemma conj_subgroup_normal_of_normal {G : Type*} [Group G] {M : Subgroup G} (hM : M.Normal)
    {P : Subgroup M} (hP : P.Characteristic) : (P.map M.subtype).Normal := by
  constructor
  intro x hx g
  rcases Subgroup.mem_map.1 hx with ⟨m, hmP, rfl⟩
  let φ : M ≃* M :=
    { toFun := fun y => ⟨g * y.1 * g⁻¹, hM.conj_mem y.1 y.2 g⟩
      invFun := fun y => ⟨g⁻¹ * y.1 * g, by
        simpa [inv_inv] using hM.conj_mem y.1 y.2 g⁻¹⟩
      left_inv := fun y => Subtype.ext (by change g⁻¹ * (g * y.1 * g⁻¹) * g = y.1; group)
      right_inv := fun y => Subtype.ext (by change g * (g⁻¹ * y.1 * g) * g⁻¹ = y.1; group)
      map_mul' := fun a b => Subtype.ext (by
        change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹)
        group) }
  have hmap : P.map φ.toMonoidHom = P := Subgroup.characteristic_iff_map_eq.1 hP φ
  have hmem : φ m ∈ P := by
    rw [← hmap]
    exact Subgroup.mem_map.2 ⟨m, hmP, rfl⟩
  exact Subgroup.mem_map.2 ⟨φ m, hmem, rfl⟩

lemma isSubnormal_map_subtype_of_normal {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.IsSubnormal) {N : Subgroup H} (hN : N.Normal) :
    (N.map H.subtype).IsSubnormal :=
  Subgroup.IsSubnormal.trans' hN.isSubnormal hH

end Helpers

section PGroupCore

/-- The `p`-core `O_p(G)`: join of all normal `p`-subgroups of `G`. -/
def pCore (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ IsPGroup p N}

lemma sSup_finset_normal_and_isPGroup {G : Type*} [Group G] {p : ℕ}
    (F : Finset (Subgroup G)) (hF : ∀ N ∈ F, N.Normal ∧ IsPGroup p N) :
    (sSup (F : Set (Subgroup G))).Normal ∧ IsPGroup p (sSup (F : Set (Subgroup G)) : Subgroup G) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, sSup_empty]
    exact ⟨Subgroup.normal_bot, IsPGroup.of_bot⟩
  | @insert A T _ ih =>
    have hA : A.Normal ∧ IsPGroup p A := hF A (Finset.mem_insert_self A T)
    have hT : (sSup (T : Set (Subgroup G))).Normal ∧
        IsPGroup p (sSup (T : Set (Subgroup G)) : Subgroup G) :=
      ih (fun N hN => hF N (Finset.mem_insert_of_mem hN))
    rw [Finset.coe_insert, sSup_insert]
    refine ⟨normal_sup hA.1 hT.1, ?_⟩
    have := hT.1
    exact hA.2.to_sup_of_normal_right hT.2

lemma pCore_normal_and_isPGroup (G : Type*) [Group G] [Finite G] (p : ℕ) :
    (pCore G p).Normal ∧ IsPGroup p (pCore G p) := by
  classical
  let S : Set (Subgroup G) := {N : Subgroup G | N.Normal ∧ IsPGroup p N}
  have hfin : S.Finite := Set.toFinite S
  let F : Finset (Subgroup G) := hfin.toFinset
  have hS_eq : S = (F : Set (Subgroup G)) := by
    ext N
    exact (hfin.mem_toFinset).symm
  change (sSup S).Normal ∧ IsPGroup p (sSup S : Subgroup G)
  rw [hS_eq]
  exact sSup_finset_normal_and_isPGroup F (fun N hN => hfin.mem_toFinset.1 hN)

lemma pCore_characteristic (G : Type*) [Group G] [Finite G] (p : ℕ) :
    (pCore G p).Characteristic := by
  rw [Subgroup.characteristic_iff_map_le]
  intro φ
  have hcore := pCore_normal_and_isPGroup G p
  have hnorm : ((pCore G p).map φ.toMonoidHom).Normal := by
    constructor
    intro y hy g
    rcases Subgroup.mem_map.1 hy with ⟨x, hx, rfl⟩
    refine Subgroup.mem_map.2 ⟨φ.symm g * x * (φ.symm g)⁻¹, hcore.1.conj_mem x hx (φ.symm g), ?_⟩
    simp
  have hpg : IsPGroup p ((pCore G p).map φ.toMonoidHom) := hcore.2.map φ.toMonoidHom
  exact le_sSup ⟨hnorm, hpg⟩

lemma le_pCore_of_isSubnormal_aux :
    ∀ (n : ℕ) (G : Type) [Group G] [Finite G], Nat.card G = n →
      ∀ (p : ℕ) (K : Subgroup G), K.IsSubnormal → IsPGroup p K → K ≤ pCore G p := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard p K hsn hp
    rcases hsn.lt_normal with rfl | ⟨M, hMn, hKM, hMlt⟩
    · exact le_sSup ⟨Subgroup.normal_top, hp⟩
    · have hMcard : Nat.card M < n := hcard ▸ card_lt_card_of_lt_top hMlt
      have hKsnM : (K.subgroupOf M).IsSubnormal := hsn.subgroupOf
      have hKpM : IsPGroup p (K.subgroupOf M) := hp.comap_subtype
      have hleM : K.subgroupOf M ≤ pCore M p := ih (Nat.card M) hMcard M rfl p (K.subgroupOf M) hKsnM hKpM
      have hK_eq : (K.subgroupOf M).map M.subtype = K := Subgroup.map_subgroupOf_eq_of_le hKM
      have hcoreM := pCore_normal_and_isPGroup M p
      have hcharM : (pCore M p).Characteristic := pCore_characteristic M p
      have hnormG : ((pCore M p).map M.subtype).Normal :=
        conj_subgroup_normal_of_normal hMn hcharM
      have hpgG : IsPGroup p ((pCore M p).map M.subtype) := hcoreM.2.map M.subtype
      calc K = (K.subgroupOf M).map M.subtype := hK_eq.symm
        _ ≤ (pCore M p).map M.subtype := Subgroup.map_mono hleM
        _ ≤ pCore G p := le_sSup ⟨hnormG, hpgG⟩

lemma le_pCore_of_isSubnormal {G : Type} [Group G] [Finite G] {p : ℕ} {K : Subgroup G}
    (hsn : K.IsSubnormal) (hp : IsPGroup p K) : K ≤ pCore G p :=
  le_pCore_of_isSubnormal_aux (Nat.card G) G rfl p K hsn hp

lemma isPGroup_of_abelian_simple {H : Type*} [Group H] [Finite H]
    (hsim : IsSimpleGroup H) (hab : ∀ a b : H, a * b = b * a) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p H := by
  have hnt : Nontrivial H := by have := hsim; infer_instance
  obtain ⟨x, hx1⟩ := exists_ne (1 : H)
  have hord_pos : 0 < orderOf x := orderOf_pos x
  have hord_ne1 : orderOf x ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.1 h)
  have hord_gt1 : 1 < orderOf x := by omega
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hord_gt1)
  let k := orderOf x / p
  have hkp : k * p = orderOf x := Nat.div_mul_cancel hpdvd
  let y : H := x ^ k
  have hy_ord : orderOf y = p := by
    have h1 : orderOf (x ^ k) = orderOf x / Nat.gcd (orderOf x) k := orderOf_pow (n := k) x
    have hkdvd : k ∣ orderOf x := ⟨p, hkp.symm⟩
    have hgcd : Nat.gcd (orderOf x) k = k := Nat.gcd_eq_right hkdvd
    rw [h1, hgcd]
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · simp [hk0] at hkp; omega
      · exact hkpos
    exact Nat.div_eq_of_eq_mul_right hk_pos hkp.symm
  let Z : Subgroup H := Subgroup.zpowers y
  have hZ_norm : Z.Normal := by
    constructor
    intro n hn g
    have : g * n * g⁻¹ = n := by rw [hab g n, mul_inv_cancel_right]
    rwa [this]
  have hZ_ne_bot : Z ≠ ⊥ := by
    intro hbot
    have hy_mem : y ∈ Z := Subgroup.mem_zpowers y
    rw [hbot, Subgroup.mem_bot] at hy_mem
    have : orderOf y = 1 := orderOf_eq_one_iff.2 hy_mem
    have := hp.one_lt
    omega
  have hZ_top : Z = ⊤ := (hsim.eq_bot_or_eq_top_of_normal Z hZ_norm).resolve_left hZ_ne_bot
  have hcardH : Nat.card H = p ^ 1 := by
    rw [pow_one, ← hy_ord, ← Nat.card_zpowers y]
    change Nat.card H = Nat.card Z
    rw [hZ_top]
    exact (Nat.card_congr (Subgroup.topEquiv (G := H)).toEquiv).symm
  exact ⟨p, hp, IsPGroup.of_card hcardH⟩

end PGroupCore

section NonAbelianSimpleSection

/-- A finite simple group that is non-abelian. -/
def NonAbelianSimple (G : Type*) [Group G] : Prop :=
  IsSimpleGroup G ∧ ∃ a b : G, a * b ≠ b * a

lemma nonAbelianSimple_of_equiv {G H : Type*} [Group G] [Group H]
    (hG : NonAbelianSimple G) (e : G ≃* H) : NonAbelianSimple H := by
  refine ⟨?_, ?_⟩
  · have : IsSimpleGroup G := hG.1
    exact MulEquiv.isSimpleGroup e.symm
  · obtain ⟨a, b, hab⟩ := hG.2
    refine ⟨e a, e b, fun h => hab (e.injective ?_)⟩
    simpa [map_mul] using h

lemma center_eq_bot_of_nonAbelianSimple {G : Type*} [Group G] (h : NonAbelianSimple G) :
    Subgroup.center G = ⊥ := by
  rcases h.1.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance with hbot | htop
  · exact hbot
  · exfalso
    obtain ⟨a, b, hab⟩ := h.2
    have ha : a ∈ Subgroup.center G := by rw [htop]; trivial
    exact hab ((Subgroup.mem_center_iff.1 ha b).symm)

lemma mem_sup_of_commute {G : Type*} [Group G] {A B : Subgroup G}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) {x : G} (hx : x ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, x = a * b := by
  let S : Subgroup G :=
    { carrier := {y | ∃ a ∈ A, ∃ b ∈ B, y = a * b}
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, A.mul_mem ha₁ ha₂, b₁ * b₂, B.mul_mem hb₁ hb₂, ?_⟩
        calc (a₁ * b₁) * (a₂ * b₂) = a₁ * (b₁ * a₂) * b₂ := by group
          _ = a₁ * (a₂ * b₁) * b₂ := by rw [hcomm a₂ ha₂ b₁ hb₁]
          _ = (a₁ * a₂) * (b₁ * b₂) := by group
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
        rw [mul_inv_rev, hcomm a⁻¹ (A.inv_mem ha) b⁻¹ (B.inv_mem hb)] }
  have hle : A ⊔ B ≤ S := sup_le
    (fun a ha => ⟨a, ha, 1, B.one_mem, by simp⟩)
    (fun b hb => ⟨1, A.one_mem, b, hb, by simp⟩)
  exact hle hx

lemma commute_sSup_right {G : Type*} [Group G] {A : Subgroup G} {S : Set (Subgroup G)}
    (h : ∀ B ∈ S, ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    ∀ a ∈ A, ∀ b ∈ sSup S, a * b = b * a := by
  intro a ha b hb
  let C : Subgroup G :=
    { carrier := {y | a * y = y * a}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy => by
        calc a * (x * y) = (a * x) * y := (mul_assoc _ _ _).symm
          _ = (x * a) * y := by rw [hx]
          _ = x * (a * y) := mul_assoc _ _ _
          _ = x * (y * a) := by rw [hy]
          _ = (x * y) * a := (mul_assoc _ _ _).symm
      inv_mem' := fun {x} hx => by
        have h1 : x⁻¹ * (a * x) * x⁻¹ = x⁻¹ * (x * a) * x⁻¹ := by rw [hx]
        simpa [mul_assoc] using h1.symm }
  have hle : sSup S ≤ C := sSup_le fun B hB y hy => h B hB a ha y hy
  exact hle hb

lemma normal_in_sSup_of_pairwise_comm {G : Type*} [Group G] {S : Set (Subgroup G)}
    {A : Subgroup G} (hcomm : ∀ B ∈ S, B ≠ A → ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    ∀ g ∈ sSup S, ∀ a ∈ A, g * a * g⁻¹ ∈ A := by
  let N : Subgroup G :=
    { carrier := {g | ∀ a ∈ A, g * a * g⁻¹ ∈ A ∧ g⁻¹ * a * g ∈ A}
      one_mem' := fun a ha => by simp [ha]
      mul_mem' := fun {x y} hx hy a ha => by
        refine ⟨?_, ?_⟩
        · have h1 : (x * y) * a * (x * y)⁻¹ = x * (y * a * y⁻¹) * x⁻¹ := by group
          rw [h1]
          exact (hx _ (hy a ha).1).1
        · have h2 : (x * y)⁻¹ * a * (x * y) = y⁻¹ * (x⁻¹ * a * x) * y := by group
          rw [h2]
          exact (hy _ (hx a ha).2).2
      inv_mem' := fun {x} hx a ha => by
        simpa [inv_inv] using And.symm (hx a ha) }
  have hle : sSup S ≤ N := by
    apply sSup_le
    intro B hB b hb a ha
    by_cases hBA : B = A
    · rw [hBA] at hb
      exact ⟨A.mul_mem (A.mul_mem hb ha) (A.inv_mem hb),
        A.mul_mem (A.mul_mem (A.inv_mem hb) ha) hb⟩
    · have hc : a * b = b * a := hcomm B hB hBA a ha b hb
      have h1 : b * a * b⁻¹ = a := by rw [← hc, mul_inv_cancel_right]
      have h2 : b⁻¹ * a * b = a := by
        calc b⁻¹ * a * b = b⁻¹ * (a * b) := mul_assoc _ _ _
          _ = b⁻¹ * (b * a) := by rw [hc]
          _ = a := inv_mul_cancel_left b a
      rw [h1, h2]
      exact ⟨ha, ha⟩
  intro g hg a ha
  exact (hle hg a ha).1

lemma center_sSup_finset_eq_bot {G : Type*} [Group G] (F : Finset (Subgroup G))
    (hsim : ∀ A ∈ F, NonAbelianSimple A)
    (hcomm : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    ∀ z ∈ sSup (F : Set (Subgroup G)),
      (∀ x ∈ sSup (F : Set (Subgroup G)), z * x = x * z) → z = 1 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro z hz _
    simpa using hz
  | @insert A T hAT ih =>
    intro z hz hzc
    have hA_sim : NonAbelianSimple A := hsim A (Finset.mem_insert_self A T)
    have hT_sim : ∀ B ∈ T, NonAbelianSimple B :=
      fun B hB => hsim B (Finset.mem_insert_of_mem hB)
    have hT_comm : ∀ B₁ ∈ T, ∀ B₂ ∈ T, B₁ ≠ B₂ → ∀ a ∈ B₁, ∀ b ∈ B₂, a * b = b * a :=
      fun B₁ h1 B₂ h2 hne =>
        hcomm B₁ (Finset.mem_insert_of_mem h1) B₂ (Finset.mem_insert_of_mem h2) hne
    have hA_T : ∀ a ∈ A, ∀ b ∈ sSup (T : Set (Subgroup G)), a * b = b * a :=
      commute_sSup_right fun B hB =>
        hcomm A (Finset.mem_insert_self A T) B (Finset.mem_insert_of_mem hB) (fun heq => hAT (heq ▸ hB))
    have hsup_eq : sSup ((insert A T : Finset (Subgroup G)) : Set (Subgroup G)) =
        A ⊔ sSup (T : Set (Subgroup G)) := by
      rw [Finset.coe_insert, sSup_insert]
    rw [hsup_eq] at hz hzc
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_commute hA_T hz
    have ha_center : (⟨a, ha⟩ : A) ∈ Subgroup.center A := by
      rw [Subgroup.mem_center_iff]
      intro x
      apply Subtype.ext
      change x.1 * a = a * x.1
      have h1 : (a * b) * x.1 = x.1 * (a * b) := hzc x.1 (Subgroup.mem_sup_left x.2)
      have hbx : x.1 * b = b * x.1 := hA_T x.1 x.2 b hb
      have h2 : a * x.1 * b = x.1 * a * b := by
        calc a * x.1 * b = a * (x.1 * b) := mul_assoc _ _ _
          _ = a * (b * x.1) := by rw [hbx]
          _ = (a * b) * x.1 := (mul_assoc _ _ _).symm
          _ = x.1 * (a * b) := h1
          _ = x.1 * a * b := (mul_assoc _ _ _).symm
      exact (mul_right_cancel h2).symm
    rw [center_eq_bot_of_nonAbelianSimple hA_sim, Subgroup.mem_bot] at ha_center
    have ha1 : a = 1 := congr_arg Subtype.val ha_center
    subst ha1
    rw [one_mul] at hzc ⊢
    exact ih hT_sim hT_comm b hb (fun x hx => hzc x (Subgroup.mem_sup_right hx))

lemma inf_eq_bot_of_commute_nonAbelianSimple {G : Type*} [Group G] {A B : Subgroup G}
    (hA : NonAbelianSimple A) (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    A ⊓ B = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hxA : x ∈ A := hx.1
  have hxB : x ∈ B := hx.2
  have hmem : (⟨x, hxA⟩ : A) ∈ Subgroup.center A := by
    rw [Subgroup.mem_center_iff]
    intro a
    apply Subtype.ext
    exact hcomm a.1 a.2 x hxB
  rw [center_eq_bot_of_nonAbelianSimple hA, Subgroup.mem_bot] at hmem
  exact Subgroup.mem_bot.2 (congr_arg Subtype.val hmem)

lemma commute_of_isSubnormal_nonAbelianSimple_aux :
    ∀ (n : ℕ) (G : Type) [Group G] [Finite G], Nat.card G = n →
      ∀ (K₁ K₂ : Subgroup G), K₁.IsSubnormal → K₂.IsSubnormal →
        NonAbelianSimple K₁ → NonAbelianSimple K₂ → K₁ ≠ K₂ →
        ∀ x ∈ K₁, ∀ y ∈ K₂, x * y = y * x := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard K₁ K₂ hsn₁ hsn₂ hsim₁ hsim₂ hne
    rcases hsn₁.lt_normal with rfl | ⟨M, hMn, hK₁M, hMlt⟩
    · -- K₁ = ⊤ contradicts K₂ ≠ ⊤ being a nontrivial subnormal subgroup of simple K₁ = ⊤
      exfalso
      have hK₂sn : (K₂.subgroupOf (⊤ : Subgroup G)).IsSubnormal := hsn₂.subgroupOf
      have hbot_or_top := hK₂sn.eq_bot_or_top_of_isSimpleGroup hsim₁.1
      rcases hbot_or_top with hbot | htop
      · have hK₂bot : K₂ = ⊥ := by
          rw [eq_bot_iff]
          intro y hy
          have : (⟨y, trivial⟩ : (⊤ : Subgroup G)) ∈ K₂.subgroupOf ⊤ := hy
          rw [hbot, Subgroup.mem_bot] at this
          exact Subgroup.mem_bot.2 (congr_arg Subtype.val this)
        have hnt : Nontrivial K₂ := by have := hsim₂.1; infer_instance
        obtain ⟨y, hy⟩ := exists_ne (1 : K₂)
        have : y.1 = 1 := Subgroup.mem_bot.1 (hK₂bot ▸ y.2)
        exact hy (Subtype.ext this)
      · have hK₂top : K₂ = ⊤ := by
          rw [eq_top_iff]
          intro y _
          have : (⟨y, trivial⟩ : (⊤ : Subgroup G)) ∈ K₂.subgroupOf ⊤ := by rw [htop]; trivial
          exact this
        exact hne hK₂top.symm
    · have hMcard : Nat.card M < n := hcard ▸ card_lt_card_of_lt_top hMlt
      by_cases hK₂M : K₂ ≤ M
      · -- Both K₁, K₂ ≤ M: apply induction hypothesis to M
        have hK₁snM : (K₁.subgroupOf M).IsSubnormal := hsn₁.subgroupOf
        have hK₂snM : (K₂.subgroupOf M).IsSubnormal := hsn₂.subgroupOf
        have hsim₁M : NonAbelianSimple (K₁.subgroupOf M) :=
          nonAbelianSimple_of_equiv hsim₁ (Subgroup.subgroupOfEquivOfLe hK₁M).symm
        have hsim₂M : NonAbelianSimple (K₂.subgroupOf M) :=
          nonAbelianSimple_of_equiv hsim₂ (Subgroup.subgroupOfEquivOfLe hK₂M).symm
        have hneM : K₁.subgroupOf M ≠ K₂.subgroupOf M := by
          intro heq
          apply hne
          rw [← Subgroup.map_subgroupOf_eq_of_le hK₁M, ← Subgroup.map_subgroupOf_eq_of_le hK₂M, heq]
        have hcommM := ih (Nat.card M) hMcard M rfl
          (K₁.subgroupOf M) (K₂.subgroupOf M) hK₁snM hK₂snM hsim₁M hsim₂M hneM
        intro x hx y hy
        have h := hcommM ⟨x, hK₁M hx⟩ hx ⟨y, hK₂M hy⟩ hy
        exact congr_arg Subtype.val h
      · -- K₂ is not contained in M
        -- First, K₂ ⊓ M = ⊥ since K₂ is simple and M is normal in G
        have hK₂_inf_M : K₂ ⊓ M = ⊥ := by
          have hnorm_in_K₂ : (M.subgroupOf K₂).Normal := Subgroup.normal_subgroupOf
          rcases hsim₂.1.eq_bot_or_eq_top_of_normal (M.subgroupOf K₂) hnorm_in_K₂ with hbot | htop
          · rw [eq_bot_iff]
            intro x hx
            have : (⟨x, hx.1⟩ : K₂) ∈ M.subgroupOf K₂ := hx.2
            rw [hbot, Subgroup.mem_bot] at this
            exact Subgroup.mem_bot.2 (congr_arg Subtype.val this)
          · exfalso
            apply hK₂M
            intro y hy
            have : (⟨y, hy⟩ : K₂) ∈ M.subgroupOf K₂ := by rw [htop]; trivial
            exact this
        -- Define the set of K₂-conjugates of K₁ inside M
        let conjK : G → Subgroup G := fun y => K₁.map (MulAut.conj y).toMonoidHom
        let S : Set (Subgroup G) := {A | ∃ y ∈ K₂, A = conjK y}
        have hS_le_M : ∀ A ∈ S, A ≤ M := by
          rintro A ⟨y, _, rfl⟩ x hx
          rcases Subgroup.mem_map.1 hx with ⟨a, ha, rfl⟩
          exact hMn.conj_mem a (hK₁M ha) y
        have hS_sn_M : ∀ A ∈ S, (A.subgroupOf M).IsSubnormal := by
          rintro A ⟨y, _, rfl⟩
          have hsnA : (conjK y).IsSubnormal := hsn₁.map (MulAut.conj y).surjective
          exact hsnA.subgroupOf
        have hS_sim : ∀ A ∈ S, NonAbelianSimple A := by
          rintro A ⟨y, _, rfl⟩
          exact nonAbelianSimple_of_equiv hsim₁ (Subgroup.equivMapOfInjective K₁ (MulAut.conj y).toMonoidHom (MulAut.conj y).injective)
        have hS_comm : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
          intro A hA B hB hAB a ha b hb
          have hAM := hS_le_M A hA
          have hBM := hS_le_M B hB
          have hneM : A.subgroupOf M ≠ B.subgroupOf M := by
            intro heq
            apply hAB
            rw [← Subgroup.map_subgroupOf_eq_of_le hAM, ← Subgroup.map_subgroupOf_eq_of_le hBM, heq]
          have hcommM := ih (Nat.card M) hMcard M rfl (A.subgroupOf M) (B.subgroupOf M)
            (hS_sn_M A hA) (hS_sn_M B hB)
            (nonAbelianSimple_of_equiv (hS_sim A hA) (Subgroup.subgroupOfEquivOfLe hAM).symm)
            (nonAbelianSimple_of_equiv (hS_sim B hB) (Subgroup.subgroupOfEquivOfLe hBM).symm)
            hneM
          exact congr_arg Subtype.val (hcommM ⟨a, hAM ha⟩ ha ⟨b, hBM hb⟩ hb)
        let N : Subgroup G := sSup S
        have hK₁_le_N : K₁ ≤ N := by
          apply le_sSup
          refine ⟨1, K₂.one_mem, ?_⟩
          ext x
          simp [conjK]
        have hN_le_M : N ≤ M := sSup_le hS_le_M
        have hN_inf_K₂ : N ⊓ K₂ = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          have : x ∈ K₂ ⊓ M := ⟨hx.2, hN_le_M hx.1⟩
          rwa [hK₂_inf_M] at this
        -- K₂ normalizes N
        have hK₂_norm_N : ∀ y ∈ K₂, ∀ u ∈ N, y * u * y⁻¹ ∈ N := by
          intro y hy
          have hmap_le : N.map (MulAut.conj y).toMonoidHom ≤ N := by
            rw [Subgroup.map_le_iff_le_comap]
            apply sSup_le
            rintro A ⟨z, hz, rfl⟩ w hw
            rcases Subgroup.mem_map.1 hw with ⟨a, ha, rfl⟩
            have hmem_yz : (y * z) * a * (y * z)⁻¹ ∈ conjK (y * z) :=
              Subgroup.mem_map.2 ⟨a, ha, rfl⟩
            have hle_N : conjK (y * z) ≤ N := le_sSup ⟨y * z, K₂.mul_mem hy hz, rfl⟩
            have htarget : y * (z * a * z⁻¹) * y⁻¹ = (y * z) * a * (y * z)⁻¹ := by group
            change y * (z * a * z⁻¹) * y⁻¹ ∈ N
            rw [htarget]
            exact hle_N hmem_yz
          intro u hu
          exact hmap_le (Subgroup.mem_map.2 ⟨u, hu, rfl⟩)
        let H₀ : Subgroup G := N ⊔ K₂
        have hN_norm_H₀ : (N.subgroupOf H₀).Normal := by
          constructor
          rintro ⟨u, huH⟩ huN ⟨g, hgH⟩
          change g * u * g⁻¹ ∈ N
          let Nnorm : Subgroup G :=
            { carrier := {w | ∀ v ∈ N, w * v * w⁻¹ ∈ N ∧ w⁻¹ * v * w ∈ N}
              one_mem' := fun v hv => by simp [hv]
              mul_mem' := fun {w₁ w₂} hw₁ hw₂ v hv => by
                refine ⟨?_, ?_⟩
                · have heq : (w₁ * w₂) * v * (w₁ * w₂)⁻¹ = w₁ * (w₂ * v * w₂⁻¹) * w₁⁻¹ := by group
                  rw [heq]
                  exact (hw₁ _ (hw₂ v hv).1).1
                · have heq : (w₁ * w₂)⁻¹ * v * (w₁ * w₂) = w₂⁻¹ * (w₁⁻¹ * v * w₁) * w₂ := by group
                  rw [heq]
                  exact (hw₂ _ (hw₁ v hv).2).2
              inv_mem' := fun {w} hw v hv => by
                simpa [inv_inv] using And.symm (hw v hv) }
          have hle : H₀ ≤ Nnorm := sup_le
            (fun a ha v hv => ⟨N.mul_mem (N.mul_mem ha hv) (N.inv_mem ha),
              N.mul_mem (N.mul_mem (N.inv_mem ha) hv) ha⟩)
            (fun y hy v hv => ⟨hK₂_norm_N y hy v hv, by
              simpa [inv_inv] using hK₂_norm_N y⁻¹ (K₂.inv_mem hy) v hv⟩)
          exact (hle hgH u huN).1
        -- K₂ is subnormal in H₀ and K₂ ≠ H₀ (since K₁ ≤ N ≤ H₀ and N ⊓ K₂ = ⊥)
        have hK₂_sn_H₀ : (K₂.subgroupOf H₀).IsSubnormal := hsn₂.subgroupOf
        have hK₂_ne_H₀ : K₂.subgroupOf H₀ ≠ ⊤ := by
          intro htop
          have hN_le_K₂ : N ≤ K₂ := by
            intro u hu
            have : (⟨u, Subgroup.mem_sup_left hu⟩ : H₀) ∈ K₂.subgroupOf H₀ := by rw [htop]; trivial
            exact this
          have hK₁_bot : K₁ ≤ ⊥ := by
            intro a ha
            have : a ∈ N ⊓ K₂ := ⟨hK₁_le_N ha, hN_le_K₂ (hK₁_le_N ha)⟩
            rwa [hN_inf_K₂] at this
          have hnt : Nontrivial K₁ := by have := hsim₁.1; infer_instance
          obtain ⟨a, ha1⟩ := exists_ne (1 : K₁)
          exact ha1 (Subtype.ext (Subgroup.mem_bot.1 (hK₁_bot a.2)))
        rcases hK₂_sn_H₀.lt_normal with htop | ⟨L, hLn, hK₂L, hLlt⟩
        · exact absurd htop hK₂_ne_H₀
        · -- Let U = N ⊓ (L.map H₀.subtype)
          let L' : Subgroup G := L.map H₀.subtype
          have hK₂_le_L' : K₂ ≤ L' := by
            intro y hy
            exact Subgroup.mem_map.2 ⟨⟨y, Subgroup.mem_sup_right hy⟩, hK₂L hy, rfl⟩
          have hL'_le_H₀ : L' ≤ H₀ := Subgroup.map_subtype_le L
          have hL'_lt_H₀ : L' < H₀ := by
            refine lt_of_le_of_ne hL'_le_H₀ fun heq => hLlt.ne ?_
            rw [eq_top_iff]
            rintro ⟨g, hgH⟩ _
            have hgL' : g ∈ L' := heq.symm ▸ hgH
            rcases Subgroup.mem_map.1 hgL' with ⟨z, hzL, hzg⟩
            have : z = ⟨g, hgH⟩ := Subtype.ext hzg
            exact this ▸ hzL
          have hL'_norm_H₀ : ∀ g ∈ H₀, ∀ x ∈ L', g * x * g⁻¹ ∈ L' := by
            intro g hg x hx
            rcases Subgroup.mem_map.1 hx with ⟨z, hzL, rfl⟩
            exact Subgroup.mem_map.2 ⟨⟨g, hg⟩ * z * ⟨g, hg⟩⁻¹, hLn.conj_mem z hzL ⟨g, hg⟩, rfl⟩
          let U : Subgroup G := N ⊓ L'
          -- Show U = ⊥ (if U ≠ ⊥ then U = N, contradicting L' < H₀)
          have hU_bot : U = ⊥ := by
            by_contra hUne
            obtain ⟨u, huU, hu1⟩ : ∃ u ∈ U, u ≠ 1 := by
              by_contra hall
              push Not at hall
              exact hUne (eq_bot_iff.2 fun x hx => Subgroup.mem_bot.2 (hall x hx))
            have hS_fin : S.Finite := Set.toFinite S
            let F : Finset (Subgroup G) := hS_fin.toFinset
            have hN_eq_F : N = sSup (F : Set (Subgroup G)) := by
              dsimp only [N, F]
              congr 1
              ext A
              exact (hS_fin.mem_toFinset).symm
            -- u cannot commute with all of N since center(N) = ⊥
            have hnot_comm_all : ¬ ∀ x ∈ N, u * x = x * u := by
              intro hc
              have := center_sSup_finset_eq_bot F
                (fun A hA => hS_sim A (hS_fin.mem_toFinset.1 hA))
                (fun A hA B hB => hS_comm A (hS_fin.mem_toFinset.1 hA) B (hS_fin.mem_toFinset.1 hB))
                u (hN_eq_F ▸ huU.1) (fun x hx => hc x (hN_eq_F.symm ▸ hx))
              exact hu1 this
            -- Hence u fails to commute with some a ∈ A for some A ∈ S
            have hex_A : ∃ A ∈ S, ∃ a ∈ A, u * a ≠ a * u := by
              by_contra hno
              push Not at hno
              apply hnot_comm_all
              intro x hx
              let C : Subgroup G :=
                { carrier := {y | u * y = y * u}
                  one_mem' := by simp
                  mul_mem' := fun {a b} ha hb => by
                    calc u * (a * b) = (u * a) * b := (mul_assoc _ _ _).symm
                      _ = (a * u) * b := by rw [ha]
                      _ = a * (u * b) := mul_assoc _ _ _
                      _ = a * (b * u) := by rw [hb]
                      _ = (a * b) * u := (mul_assoc _ _ _).symm
                  inv_mem' := fun {a} ha => by
                    have h1 : a⁻¹ * (u * a) * a⁻¹ = a⁻¹ * (a * u) * a⁻¹ := by rw [ha]
                    simpa [mul_assoc] using h1.symm }
              have hle : N ≤ C := sSup_le fun A hA a ha => hno A hA a ha
              exact hle hx
            obtain ⟨A, hAS, a, haA, huane⟩ := hex_A
            -- The commutator c = u * a * u⁻¹ * a⁻¹ lies in U ⊓ A and is ≠ 1
            let c : G := u * a * u⁻¹ * a⁻¹
            have hc1 : c ≠ 1 := by
              intro h1
              apply huane
              have h2 : u * a * u⁻¹ = a := by
                have := congr_arg (· * a) h1
                simpa [c, mul_assoc] using this
              have := congr_arg (· * u) h2
              simpa [mul_assoc] using this
            have haN : a ∈ N := le_sSup hAS haA
            have hcA : c ∈ A := by
              have h1 : u * a * u⁻¹ ∈ A :=
                normal_in_sSup_of_pairwise_comm (fun B hB hBA => hS_comm A hAS B hB hBA.symm)
                  u huU.1 a haA
              exact A.mul_mem h1 (A.inv_mem haA)
            have hcU : c ∈ U := by
              have hcN : c ∈ N :=
                N.mul_mem (N.mul_mem (N.mul_mem huU.1 haN) (N.inv_mem huU.1)) (N.inv_mem haN)
              have hcL' : c ∈ L' := by
                have heq : c = u * (a * u⁻¹ * a⁻¹) := by dsimp only [c]; group
                rw [heq]
                exact L'.mul_mem huU.2
                  (hL'_norm_H₀ a (Subgroup.mem_sup_left haN) u⁻¹ (L'.inv_mem huU.2))
              exact ⟨hcN, hcL'⟩
            -- Since A is simple and U ⊓ A ◁ A is nontrivial, A ≤ U
            have hU_norm_A : (U.subgroupOf A).Normal := by
              constructor
              rintro ⟨w, hwA⟩ hwU ⟨b, hbA⟩
              change b * w * b⁻¹ ∈ U
              have hbN : b ∈ N := le_sSup hAS hbA
              exact ⟨N.mul_mem (N.mul_mem hbN hwU.1) (N.inv_mem hbN),
                hL'_norm_H₀ b (Subgroup.mem_sup_left hbN) w hwU.2⟩
            have hUA_ne_bot : U.subgroupOf A ≠ ⊥ := by
              intro hbot
              have : (⟨c, hcA⟩ : A) ∈ U.subgroupOf A := hcU
              rw [hbot, Subgroup.mem_bot] at this
              exact hc1 (congr_arg Subtype.val this)
            have hA_le_U : A ≤ U := by
              have htop := ((hS_sim A hAS).1.eq_bot_or_eq_top_of_normal
                (U.subgroupOf A) hU_norm_A).resolve_left hUA_ne_bot
              intro x hx
              have : (⟨x, hx⟩ : A) ∈ U.subgroupOf A := by rw [htop]; trivial
              exact this
            -- Conjugate A = conjK y by K₂ to get every B ∈ S inside U
            rcases hAS with ⟨y, hyK₂, rfl⟩
            have hN_le_U : N ≤ U := by
              apply sSup_le
              rintro B ⟨z, hzK₂, rfl⟩ w hw
              rcases Subgroup.mem_map.1 hw with ⟨t, htK₁, rfl⟩
              have htA : y * t * y⁻¹ ∈ conjK y := Subgroup.mem_map.2 ⟨t, htK₁, rfl⟩
              have htU : y * t * y⁻¹ ∈ U := hA_le_U htA
              have hzy : z * y⁻¹ ∈ K₂ := K₂.mul_mem hzK₂ (K₂.inv_mem hyK₂)
              have hconjU : (z * y⁻¹) * (y * t * y⁻¹) * (z * y⁻¹)⁻¹ ∈ U :=
                ⟨hK₂_norm_N (z * y⁻¹) hzy _ htU.1,
                  hL'_norm_H₀ (z * y⁻¹) (Subgroup.mem_sup_right hzy) _ htU.2⟩
              have heq : (z * y⁻¹) * (y * t * y⁻¹) * (z * y⁻¹)⁻¹ = z * t * z⁻¹ := by group
              rw [heq] at hconjU
              simpa [MulAut.conj_apply] using hconjU
            have hN_le_L' : N ≤ L' := fun x hx => (hN_le_U hx).2
            have hH₀_le_L' : H₀ ≤ L' := sup_le hN_le_L' hK₂_le_L'
            exact not_le_of_gt hL'_lt_H₀ hH₀_le_L'
          -- Now U = N ⊓ L' = ⊥, and both N and L' are normal in H₀, so [N, L'] = 1!
          intro x hxK₁ y hyK₂
          have hxN : x ∈ N := hK₁_le_N hxK₁
          have hyL' : y ∈ L' := hK₂_le_L' hyK₂
          have hcomm_mem : x * y * x⁻¹ * y⁻¹ ∈ U := by
            refine ⟨?_, ?_⟩
            · have heq : x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) := by group
              rw [heq]
              exact N.mul_mem hxN (hK₂_norm_N y hyK₂ x⁻¹ (N.inv_mem hxN))
            · exact L'.mul_mem (hL'_norm_H₀ x (Subgroup.mem_sup_left hxN) y hyL') (L'.inv_mem hyL')
          rw [hU_bot, Subgroup.mem_bot] at hcomm_mem
          have h1 : x * y * x⁻¹ = y := by
            have := congr_arg (· * y) hcomm_mem
            simpa [mul_assoc] using this
          have := congr_arg (· * x) h1
          simpa [mul_assoc] using this

lemma commute_of_isSubnormal_nonAbelianSimple {G : Type} [Group G] [Finite G]
    {K₁ K₂ : Subgroup G} (hsn₁ : K₁.IsSubnormal) (hsn₂ : K₂.IsSubnormal)
    (hsim₁ : NonAbelianSimple K₁) (hsim₂ : NonAbelianSimple K₂) (hne : K₁ ≠ K₂) :
    ∀ x ∈ K₁, ∀ y ∈ K₂, x * y = y * x :=
  commute_of_isSubnormal_nonAbelianSimple_aux (Nat.card G) G rfl K₁ K₂ hsn₁ hsn₂ hsim₁ hsim₂ hne

/-- Build an automorphism of `G` swapping two distinct factors `K₀, K₁` in an internal direct
product `K₀ ⊔ K₁ ⊔ R = ⊤` of pairwise-commuting subgroups with `K₀, K₁` non-abelian simple. -/
lemma exists_aut_swap {G : Type} [Group G] {K₀ K₁ R : Subgroup G}
    (hsim₀ : NonAbelianSimple K₀) (hsim₁ : NonAbelianSimple K₁)
    (e : K₀ ≃* K₁)
    (h01 : ∀ a ∈ K₀, ∀ b ∈ K₁, a * b = b * a)
    (h0R : ∀ a ∈ K₀, ∀ r ∈ R, a * r = r * a)
    (h1R : ∀ b ∈ K₁, ∀ r ∈ R, b * r = r * b)
    (htop : K₀ ⊔ K₁ ⊔ R = ⊤) :
    ∃ σ : G ≃* G, ∀ a : K₀, σ a.1 = (e a).1 := by
  -- Define φ : (K₀ × K₁) × R →* G by ((a, b), r) ↦ a * b * r
  let φ_hom : (K₀ × K₁) × R →* G :=
    { toFun := fun p => p.1.1.1 * p.1.2.1 * p.2.1
      map_one' := by simp
      map_mul' := by
        rintro ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
        change (a₁.1 * a₂.1) * (b₁.1 * b₂.1) * (r₁.1 * r₂.1) =
          (a₁.1 * b₁.1 * r₁.1) * (a₂.1 * b₂.1 * r₂.1)
        have hba : a₂.1 * b₁.1 = b₁.1 * a₂.1 := h01 a₂.1 a₂.2 b₁.1 b₁.2
        have hra : a₂.1 * r₁.1 = r₁.1 * a₂.1 := h0R a₂.1 a₂.2 r₁.1 r₁.2
        have hrb : b₂.1 * r₁.1 = r₁.1 * b₂.1 := h1R b₂.1 b₂.2 r₁.1 r₁.2
        calc (a₁.1 * a₂.1) * (b₁.1 * b₂.1) * (r₁.1 * r₂.1)
            = a₁.1 * (a₂.1 * b₁.1) * b₂.1 * r₁.1 * r₂.1 := by group
          _ = a₁.1 * (b₁.1 * a₂.1) * b₂.1 * r₁.1 * r₂.1 := by rw [hba]
          _ = a₁.1 * b₁.1 * a₂.1 * (b₂.1 * r₁.1) * r₂.1 := by group
          _ = a₁.1 * b₁.1 * a₂.1 * (r₁.1 * b₂.1) * r₂.1 := by rw [hrb]
          _ = a₁.1 * b₁.1 * (a₂.1 * r₁.1) * b₂.1 * r₂.1 := by group
          _ = a₁.1 * b₁.1 * (r₁.1 * a₂.1) * b₂.1 * r₂.1 := by rw [hra]
          _ = (a₁.1 * b₁.1 * r₁.1) * (a₂.1 * b₂.1 * r₂.1) := by group }
  have h0_1R : ∀ a ∈ K₀, ∀ y ∈ K₁ ⊔ R, a * y = y * a := by
    intro a ha y hy
    let Za : Subgroup G :=
      { carrier := {w | a * w = w * a}
        one_mem' := by simp
        mul_mem' := fun {u v} hu hv => by
          calc a * (u * v) = (a * u) * v := (mul_assoc _ _ _).symm
            _ = (u * a) * v := by rw [hu]
            _ = u * (a * v) := mul_assoc _ _ _
            _ = u * (v * a) := by rw [hv]
            _ = (u * v) * a := (mul_assoc _ _ _).symm
        inv_mem' := fun {u} hu => by
          have h1 : u⁻¹ * (a * u) * u⁻¹ = u⁻¹ * (u * a) * u⁻¹ := by rw [hu]
          simpa [mul_assoc] using h1.symm }
    have hle : K₁ ⊔ R ≤ Za := sup_le (fun b hb => h01 a ha b hb) (fun r hr => h0R a ha r hr)
    exact hle hy
  have hinf₀ : K₀ ⊓ (K₁ ⊔ R) = ⊥ := inf_eq_bot_of_commute_nonAbelianSimple hsim₀ h0_1R
  have hinf₁ : K₁ ⊓ R = ⊥ := inf_eq_bot_of_commute_nonAbelianSimple hsim₁ h1R
  have hφ_inj : Function.Injective φ_hom := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨⟨a, b⟩, r⟩ hker
    have h1 : a.1 * b.1 * r.1 = 1 := hker
    have ha_mem : a.1 ∈ K₀ ⊓ (K₁ ⊔ R) := by
      refine ⟨a.2, ?_⟩
      have ha_eq : a.1 = (b.1 * r.1)⁻¹ := by
        have := congr_arg (· * (b.1 * r.1)⁻¹) h1
        simpa [mul_assoc] using this
      rw [ha_eq]
      exact (K₁ ⊔ R).inv_mem ((K₁ ⊔ R).mul_mem (Subgroup.mem_sup_left b.2) (Subgroup.mem_sup_right r.2))
    rw [hinf₀, Subgroup.mem_bot] at ha_mem
    have ha1 : a = 1 := Subtype.ext ha_mem
    have h2 : b.1 * r.1 = 1 := by simpa [ha_mem] using h1
    have hb_mem : b.1 ∈ K₁ ⊓ R := by
      refine ⟨b.2, ?_⟩
      have hb_eq : b.1 = r.1⁻¹ := by
        have := congr_arg (· * r.1⁻¹) h2
        simpa [mul_assoc] using this
      rw [hb_eq]
      exact R.inv_mem r.2
    rw [hinf₁, Subgroup.mem_bot] at hb_mem
    have hb1 : b = 1 := Subtype.ext hb_mem
    have hr1 : r = 1 := Subtype.ext (by simpa [hb_mem] using h2)
    rw [Subgroup.mem_bot]
    exact Prod.ext (Prod.ext ha1 hb1) hr1
  have hφ_surj : Function.Surjective φ_hom := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← htop]
    refine sup_le (sup_le ?_ ?_) ?_
    · intro a ha
      exact ⟨((⟨a, ha⟩, 1), 1), by simp [φ_hom]⟩
    · intro b hb
      exact ⟨((1, ⟨b, hb⟩), 1), by simp [φ_hom]⟩
    · intro r hr
      exact ⟨((1, 1), ⟨r, hr⟩), by simp [φ_hom]⟩
  let φ : (K₀ × K₁) × R ≃* G := MulEquiv.ofBijective φ_hom ⟨hφ_inj, hφ_surj⟩
  let swap : (K₀ × K₁) × R ≃* (K₀ × K₁) × R :=
    { toFun := fun p => ((e.symm p.1.2, e p.1.1), p.2)
      invFun := fun p => ((e.symm p.1.2, e p.1.1), p.2)
      left_inv := fun ⟨⟨a, b⟩, r⟩ => by simp
      right_inv := fun ⟨⟨a, b⟩, r⟩ => by simp
      map_mul' := fun ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩ => by simp }
  let σ : G ≃* G := φ.symm.trans (swap.trans φ)
  refine ⟨σ, fun a => ?_⟩
  have hφa : φ ((a, 1), 1) = a.1 := by
    change φ_hom ((a, 1), 1) = a.1
    simp [φ_hom]
  have hsymm : φ.symm a.1 = ((a, 1), 1) := by
    rw [← hφa, MulEquiv.symm_apply_apply]
  change φ (swap (φ.symm a.1)) = (e a).1
  rw [hsymm]
  change φ_hom ((e.symm 1, e a), 1) = (e a).1
  simp [φ_hom]

end NonAbelianSimpleSection

section MainProof

theorem solve (G : Type) [Group G] [Finite G]
    (hgen : ∀ H : Subgroup G, H.IsSubnormal → H ≠ ⊥ →
      sSup {K : Subgroup G | K.IsSubnormal ∧ Nonempty (K ≃* H)} = ⊤) :
    CharSimple G ∨ ∃ p : ℕ, p.Prime ∧ IsPGroup p G := by
  by_cases hnt : Nontrivial G
  · -- Pick a nontrivial subnormal subgroup H of minimal cardinality
    have hex_card : {m : ℕ | ∃ H : Subgroup G, H.IsSubnormal ∧ H ≠ ⊥ ∧ Nat.card H = m}.Nonempty := by
      refine ⟨Nat.card (⊤ : Subgroup G), ⊤, Subgroup.IsSubnormal.top, ?_, rfl⟩
      intro hbot
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      have : g ∈ (⊥ : Subgroup G) := by rw [← hbot]; trivial
      exact hg (Subgroup.mem_bot.1 this)
    obtain ⟨H, hHsn, hHne, hHcard⟩ := Nat.sInf_mem hex_card
    have hHmin : ∀ M : Subgroup G, M.IsSubnormal → M ≠ ⊥ → Nat.card H ≤ Nat.card M := by
      intro M hMsn hMne
      rw [hHcard]
      exact Nat.sInf_le ⟨M, hMsn, hMne, rfl⟩
    -- H is a simple group
    have hHnt : Nontrivial H := by
      have : ∃ x ∈ H, x ≠ 1 := by
        by_contra h
        push Not at h
        exact hHne (eq_bot_iff.2 fun x hx => Subgroup.mem_bot.2 (h x hx))
      obtain ⟨x, hx, hx1⟩ := this
      exact ⟨⟨⟨x, hx⟩, 1, fun heq => hx1 (congr_arg Subtype.val heq)⟩⟩
    have hHsim : IsSimpleGroup H := by
      refine ⟨fun N hN => ?_⟩
      by_cases hNbot : N = ⊥
      · exact Or.inl hNbot
      · right
        let M : Subgroup G := N.map H.subtype
        have hMsn : M.IsSubnormal := isSubnormal_map_subtype_of_normal hHsn hN
        have hMne : M ≠ ⊥ := by
          intro hMbot
          apply hNbot
          rw [eq_bot_iff]
          intro y hy
          have : y.1 ∈ M := Subgroup.mem_map.2 ⟨y, hy, rfl⟩
          rw [hMbot, Subgroup.mem_bot] at this
          exact Subgroup.mem_bot.2 (Subtype.ext this)
        have hcard_le : Nat.card H ≤ Nat.card M := hHmin M hMsn hMne
        have hcard_M : Nat.card M = Nat.card N :=
          Nat.card_congr (Subgroup.equivMapOfInjective N H.subtype Subtype.coe_injective).toEquiv.symm
        by_contra hNtop
        have hNlt : N < ⊤ := lt_top_iff_ne_top.2 hNtop
        have hlt := card_lt_card_of_lt_top hNlt
        omega
    let S : Set (Subgroup G) := {K : Subgroup G | K.IsSubnormal ∧ Nonempty (K ≃* H)}
    have hS_top : sSup S = ⊤ := hgen H hHsn hHne
    by_cases hab : ∀ a b : H, a * b = b * a
    · -- Case 1: H is abelian simple, hence a p-group; all K ∈ S lie in O_p(G)
      right
      obtain ⟨p, hp, hHp⟩ := isPGroup_of_abelian_simple hHsim hab
      refine ⟨p, hp, ?_⟩
      have htop_le : (⊤ : Subgroup G) ≤ pCore G p := by
        rw [← hS_top]
        apply sSup_le
        rintro K ⟨hKsn, ⟨e⟩⟩
        exact le_pCore_of_isSubnormal hKsn (hHp.of_equiv e.symm)
      have hcore_top : pCore G p = ⊤ := top_unique htop_le
      have hpg_top : IsPGroup p (⊤ : Subgroup G) := hcore_top ▸ (pCore_normal_and_isPGroup G p).2
      exact hpg_top.of_equiv Subgroup.topEquiv
    · -- Case 2: H is non-abelian simple; G is characteristically simple
      left
      push Not at hab
      have hHnas : NonAbelianSimple H := ⟨hHsim, hab⟩
      have hS_nas : ∀ K ∈ S, NonAbelianSimple K := by
        rintro K ⟨_, ⟨e⟩⟩
        exact nonAbelianSimple_of_equiv hHnas e.symm
      have hS_comm : ∀ K₁ ∈ S, ∀ K₂ ∈ S, K₁ ≠ K₂ → ∀ x ∈ K₁, ∀ y ∈ K₂, x * y = y * x :=
        fun K₁ h1 K₂ h2 hne =>
          commute_of_isSubnormal_nonAbelianSimple h1.1 h2.1 (hS_nas K₁ h1) (hS_nas K₂ h2) hne
      have hS_norm : ∀ K ∈ S, K.Normal := by
        intro K hK
        constructor
        intro a ha g
        exact normal_in_sSup_of_pairwise_comm (fun B hB hBK => hS_comm K hK B hB hBK.symm)
          g (hS_top.symm ▸ Subgroup.mem_top g) a ha
      refine ⟨hnt, fun C hC => ?_⟩
      by_cases hCbot : C = ⊥
      · exact Or.inl hCbot
      · right
        obtain ⟨c, hcC, hc1⟩ : ∃ c ∈ C, c ≠ 1 := by
          by_contra h
          push Not at h
          exact hCbot (eq_bot_iff.2 fun x hx => Subgroup.mem_bot.2 (h x hx))
        -- Since center(G) = ⊥, c fails to commute with some element of some K₀ ∈ S
        have hS_fin : S.Finite := Set.toFinite S
        let F : Finset (Subgroup G) := hS_fin.toFinset
        have hF_top : sSup (F : Set (Subgroup G)) = ⊤ := by
          have : (F : Set (Subgroup G)) = S := by ext K; exact hS_fin.mem_toFinset
          rw [this, hS_top]
        have hnot_comm : ¬ ∀ x : G, c * x = x * c := by
          intro hcomm
          exact hc1 (center_sSup_finset_eq_bot F
            (fun K hK => hS_nas K (hS_fin.mem_toFinset.1 hK))
            (fun K₁ h1 K₂ h2 => hS_comm K₁ (hS_fin.mem_toFinset.1 h1) K₂ (hS_fin.mem_toFinset.1 h2))
            c (hF_top.symm ▸ Subgroup.mem_top c) (fun x _ => hcomm x))
        have hex_K₀ : ∃ K₀ ∈ S, ∃ a ∈ K₀, c * a ≠ a * c := by
          by_contra hno
          push Not at hno
          apply hnot_comm
          intro x
          let Zc : Subgroup G :=
            { carrier := {y | c * y = y * c}
              one_mem' := by simp
              mul_mem' := fun {a b} ha hb => by
                calc c * (a * b) = (c * a) * b := (mul_assoc _ _ _).symm
                  _ = (a * c) * b := by rw [ha]
                  _ = a * (c * b) := mul_assoc _ _ _
                  _ = a * (b * c) := by rw [hb]
                  _ = (a * b) * c := (mul_assoc _ _ _).symm
              inv_mem' := fun {a} ha => by
                have h1 : a⁻¹ * (c * a) * a⁻¹ = a⁻¹ * (a * c) * a⁻¹ := by rw [ha]
                simpa [mul_assoc] using h1.symm }
          have hle : (⊤ : Subgroup G) ≤ Zc := by
            rw [← hS_top]
            exact sSup_le fun K hK a ha => hno K hK a ha
          exact hle (Subgroup.mem_top x)
        obtain ⟨K₀, hK₀S, a, haK₀, hcane⟩ := hex_K₀
        -- Commutator c * a * c⁻¹ * a⁻¹ lies in C ⊓ K₀ and is ≠ 1, so K₀ ≤ C
        let w : G := c * a * c⁻¹ * a⁻¹
        have hw1 : w ≠ 1 := by
          intro h1
          apply hcane
          have h2 : c * a * c⁻¹ = a := by
            have := congr_arg (· * a) h1
            simpa [w, mul_assoc] using this
          have := congr_arg (· * c) h2
          simpa [mul_assoc] using this
        have hCn : C.Normal := @Subgroup.normal_of_characteristic G _ C hC
        have hwC : w ∈ C := by
          have heq : w = c * (a * c⁻¹ * a⁻¹) := by dsimp only [w]; group
          rw [heq]
          exact C.mul_mem hcC (hCn.conj_mem c⁻¹ (C.inv_mem hcC) a)
        have hwK₀ : w ∈ K₀ :=
          K₀.mul_mem ((hS_norm K₀ hK₀S).conj_mem a haK₀ c) (K₀.inv_mem haK₀)
        have hCK₀_norm : (C.subgroupOf K₀).Normal := @Subgroup.normal_subgroupOf G _ K₀ C hCn
        have hCK₀_ne_bot : C.subgroupOf K₀ ≠ ⊥ := by
          intro hbot
          have : (⟨w, hwK₀⟩ : K₀) ∈ C.subgroupOf K₀ := hwC
          rw [hbot, Subgroup.mem_bot] at this
          exact hw1 (congr_arg Subtype.val this)
        have hK₀_le_C : K₀ ≤ C := by
          have htop := ((hS_nas K₀ hK₀S).1.eq_bot_or_eq_top_of_normal
            (C.subgroupOf K₀) hCK₀_norm).resolve_left hCK₀_ne_bot
          intro x hx
          have : (⟨x, hx⟩ : K₀) ∈ C.subgroupOf K₀ := by rw [htop]; trivial
          exact this
        -- For every K₁ ∈ S, swap K₀ and K₁ via an automorphism to deduce K₁ ≤ C
        have htop_le_C : (⊤ : Subgroup G) ≤ C := by
          rw [← hS_top]
          apply sSup_le
          intro K₁ hK₁S
          by_cases heq : K₁ = K₀
          · exact heq ▸ hK₀_le_C
          · let R : Subgroup G := sSup (S \ {K₀, K₁})
            have h0R : ∀ x ∈ K₀, ∀ r ∈ R, x * r = r * x :=
              commute_sSup_right fun B hB =>
                hS_comm K₀ hK₀S B hB.1 (fun h => hB.2 (Or.inl h.symm))
            have h1R : ∀ y ∈ K₁, ∀ r ∈ R, y * r = r * y :=
              commute_sSup_right fun B hB =>
                hS_comm K₁ hK₁S B hB.1 (fun h => hB.2 (Or.inr h.symm))
            have hdecomp : K₀ ⊔ K₁ ⊔ R = ⊤ := by
              rw [← hS_top]
              apply le_antisymm
              · exact sup_le (sup_le (le_sSup hK₀S) (le_sSup hK₁S))
                  (sSup_le fun B hB => le_sSup hB.1)
              · apply sSup_le
                intro B hB
                by_cases h0 : B = K₀
                · rw [h0]; exact le_sup_of_le_left le_sup_left
                · by_cases h1 : B = K₁
                  · rw [h1]; exact le_sup_of_le_left le_sup_right
                  · exact le_sup_of_le_right (le_sSup ⟨hB, by simp [h0, h1]⟩)
            obtain ⟨e₀⟩ := hK₀S.2
            obtain ⟨e₁⟩ := hK₁S.2
            let e : K₀ ≃* K₁ := e₀.trans e₁.symm
            obtain ⟨σ, hσ⟩ := exists_aut_swap (hS_nas K₀ hK₀S) (hS_nas K₁ hK₁S) e
              (hS_comm K₀ hK₀S K₁ hK₁S (Ne.symm heq)) h0R h1R hdecomp
            have hmapC : C.map σ.toMonoidHom = C := Subgroup.characteristic_iff_map_eq.1 hC σ
            intro y hyK₁
            let x : K₀ := e.symm ⟨y, hyK₁⟩
            have hy_eq : σ x.1 = y := by
              have := hσ x
              simpa [x] using this
            rw [← hmapC]
            exact Subgroup.mem_map.2 ⟨x.1, hK₀_le_C x.2, hy_eq⟩
        exact top_unique htop_le_C
  · -- Trivial group is a 2-group
    right
    refine ⟨2, Nat.prime_two, fun g => ⟨0, ?_⟩⟩
    have : Subsingleton G := not_nontrivial_iff_subsingleton.1 hnt
    simp [Subsingleton.elim g 1]

end MainProof

end S_mo_46984_Proof
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_46984.main := by
  intro G _ _ hgen
  exact OMA.S_mo_46984_Proof.solve G hgen
