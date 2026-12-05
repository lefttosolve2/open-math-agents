import OMAStatements.S_mo_501665

-- Problem: Counting pairs of subgroups of $\mathbb{Z}^n$ whose intersection has given prime power index
-- Upstream: formal-conjectures statements/mo-501665.lean:0 (declaration OMA.S_mo_501665.main)
-- Credit: @scott-cmd11 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_501665.Proof

open Polynomial PowerSeries

private lemma subtype_heq {α : Type*} {p q : α → Prop} {x : α} (hp : p x) (hq : q x)
    (h : p = q) : (⟨x, hp⟩ : Subtype p) ≍ (⟨x, hq⟩ : Subtype q) := by
  subst h; rfl

/-! ### Helper lemmas on finite-index subgroups of `Fin n → ℤ` -/

/-- If `G` has finite index `m > 0` in `A`, then `m • x ∈ G` for every `x : A`. -/
lemma index_nsmul_mem {A : Type*} [AddCommGroup A] (G : AddSubgroup A)
    (hG : G.index ≠ 0) (x : A) : G.index • x ∈ G := by
  have hfin : Finite (A ⧸ G) := Nat.finite_of_card_ne_zero hG
  haveI : Fintype (A ⧸ G) := Fintype.ofFinite (A ⧸ G)
  have hcard : Fintype.card (A ⧸ G) = G.index := by
    rw [AddSubgroup.index, Nat.card_eq_fintype_card]
  have hdvd : addOrderOf (QuotientAddGroup.mk x : A ⧸ G) ∣ G.index := by
    rw [← hcard]
    exact addOrderOf_dvd_card
  obtain ⟨q, hq⟩ := hdvd
  have hzero : (G.index • (QuotientAddGroup.mk x : A ⧸ G)) = 0 := by
    rw [hq, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  rw [← QuotientAddGroup.mk_nsmul] at hzero
  exact (QuotientAddGroup.eq_zero_iff _).mp hzero

/-- Every finite-index subgroup of `Fin n → ℤ` is additively isomorphic to `Fin n → ℤ`. -/
lemma nonempty_addEquiv_of_index_ne_zero {n : ℕ} (S : AddSubgroup (Fin n → ℤ))
    (hS : S.index ≠ 0) : Nonempty (S ≃+ (Fin n → ℤ)) := by
  let M : Submodule ℤ (Fin n → ℤ) := S.toIntSubmodule
  have hfree : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  have hfin : Module.Finite ℤ M := inferInstance
  -- Show finrank ℤ M = n using the injection x ↦ S.index • x
  let f : (Fin n → ℤ) →ₗ[ℤ] M :=
    { toFun := fun x => ⟨S.index • x, index_nsmul_mem S hS x⟩
      map_add' := fun x y => Subtype.ext (nsmul_add x y S.index)
      map_smul' := fun c x => Subtype.ext (smul_comm S.index c x) }
  have hf_inj : Function.Injective f := by
    intro x y hxy
    ext i
    have h1 : (S.index : ℤ) * x i = (S.index : ℤ) * y i := by
      simpa [f, zsmul_eq_mul] using congrFun (congrArg Subtype.val hxy) i
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hS) h1
  have hle1 : Module.finrank ℤ (Fin n → ℤ) ≤ Module.finrank ℤ M :=
    LinearMap.finrank_le_finrank_of_injective hf_inj
  have hle2 : Module.finrank ℤ M ≤ Module.finrank ℤ (Fin n → ℤ) :=
    Submodule.finrank_le M
  have hrank : Module.finrank ℤ M = n := by
    have hfn : Module.finrank ℤ (Fin n → ℤ) = n := Module.finrank_fin_fun ℤ
    omega
  let b := Module.finBasis ℤ M
  let e1 : M ≃ₗ[ℤ] (Fin (Module.finrank ℤ M) → ℤ) := b.equivFun
  let e2 : (Fin (Module.finrank ℤ M) → ℤ) ≃+ (Fin n → ℤ) :=
    { toFun := fun g i => g (finCongr hrank.symm i)
      invFun := fun g i => g (finCongr hrank i)
      left_inv := fun g => by ext i; simp
      right_inv := fun g => by ext i; simp
      map_add' := fun g₁ g₂ => by ext i; simp }
  exact ⟨e1.toAddEquiv.trans e2⟩

/-- `{G : AddSubgroup (Fin n → ℤ) // G.index = m}` is finite for `m ≠ 0`. -/
lemma finite_subgroups_of_index {n m : ℕ} (hm : m ≠ 0) :
    Finite {G : AddSubgroup (Fin n → ℤ) // G.index = m} := by
  haveI : NeZero m := ⟨hm⟩
  let π : (Fin n → ℤ) →+ (Fin n → ZMod m) :=
    { toFun := fun x i => (x i : ZMod m)
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
  have hker : ∀ x, π x = 0 → ∃ y : Fin n → ℤ, m • y = x := by
    intro x hx
    have hdiv : ∀ i, (m : ℤ) ∣ x i := fun i => by
      have hi : (x i : ZMod m) = 0 := congrFun hx i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) m).mp hi
    choose y hy using hdiv
    refine ⟨y, ?_⟩
    ext i
    simp [hy i, mul_comm]
  refine Finite.of_injective
    (fun G : {G : AddSubgroup (Fin n → ℤ) // G.index = m} =>
      (G.1.map π : Set (Fin n → ZMod m))) ?_
  intro G₁ G₂ hEq
  dsimp only at hEq
  apply Subtype.ext
  ext x
  have hmem : ∀ (G : {G : AddSubgroup (Fin n → ℤ) // G.index = m}),
      x ∈ G.1 ↔ π x ∈ (G.1.map π : Set (Fin n → ZMod m)) := by
    intro G
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hdiff : π (x - y) = 0 := by simp [map_sub, hyx]
      obtain ⟨z, hz⟩ := hker (x - y) hdiff
      have hmz : m • z ∈ G.1 := by
        have h := index_nsmul_mem G.1 (by rw [G.2]; exact hm) z
        rwa [G.2] at h
      rw [hz] at hmz
      have : x = (x - y) + y := by abel
      rw [this]
      exact G.1.add_mem hmz hy
  rw [hmem G₁, hmem G₂, hEq]

/-- Second isomorphism theorem for `relIndex`: `G.relIndex (G ⊔ H) = (G ⊓ H).relIndex H`. -/
lemma relIndex_sup_eq_relIndex_inf {A : Type*} [AddCommGroup A] (G H : AddSubgroup A) :
    G.relIndex (G ⊔ H) = (G ⊓ H).relIndex H := by
  let φ : H →+ (↥(G ⊔ H) ⧸ G.addSubgroupOf (G ⊔ H)) :=
    { toFun := fun h => QuotientAddGroup.mk ⟨h.1, le_sup_right (a := G) (b := H) h.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective φ := by
    intro q
    refine Quotient.inductionOn' q fun ⟨x, hx⟩ => ?_
    rcases AddSubgroup.mem_sup.mp hx with ⟨g, hg, h, hh, rfl⟩
    refine ⟨⟨h, hh⟩, ?_⟩
    change (QuotientAddGroup.mk ⟨h, le_sup_right (a := G) (b := H) hh⟩ :
      ↥(G ⊔ H) ⧸ G.addSubgroupOf (G ⊔ H)) = QuotientAddGroup.mk ⟨g + h, hx⟩
    rw [QuotientAddGroup.eq]
    change -h + (g + h) ∈ G
    have : -h + (g + h) = g := by abel
    rw [this]
    exact hg
  have hker : φ.ker = (G ⊓ H).addSubgroupOf H := by
    ext ⟨h, hh⟩
    change (QuotientAddGroup.mk ⟨h, le_sup_right (a := G) (b := H) hh⟩ :
      ↥(G ⊔ H) ⧸ G.addSubgroupOf (G ⊔ H)) = 0 ↔ h ∈ G ∧ h ∈ H
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨fun hg => ⟨hg, hh⟩, fun hgh => hgh.1⟩
  have e := QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
  have e' := (QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans e
  exact (Nat.card_congr e'.toEquiv).symm

/-- Lattice index identity: `(G ⊓ H).index * (G ⊔ H).index = G.index * H.index`. -/
lemma index_inf_mul_index_sup {A : Type*} [AddCommGroup A] (G H : AddSubgroup A) :
    (G ⊓ H).index * (G ⊔ H).index = G.index * H.index := by
  have h1 : G.relIndex (G ⊔ H) = (G ⊓ H).relIndex H := relIndex_sup_eq_relIndex_inf G H
  have h2 : (G ⊓ H).relIndex H * H.index = (G ⊓ H).index :=
    AddSubgroup.relIndex_mul_index inf_le_right
  have h3 : G.relIndex (G ⊔ H) * (G ⊔ H).index = G.index :=
    AddSubgroup.relIndex_mul_index le_sup_left
  calc
    (G ⊓ H).index * (G ⊔ H).index
        = (G ⊓ H).relIndex H * H.index * (G ⊔ H).index := by rw [← h2]
    _ = G.relIndex (G ⊔ H) * (G ⊔ H).index * H.index := by rw [← h1]; ring
    _ = G.index * H.index := by rw [h3]

/-- If `e : A ≃+ B` is an additive equivalence, then `(G.map e.toAddMonoidHom).index = G.index`. -/
lemma index_map_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (G : AddSubgroup A) :
    (G.map e.toAddMonoidHom).index = G.index := by
  exact AddSubgroup.index_map_equiv G e

/-! ### Counting subgroups of `Fin n → ℤ` of index `p ^ k` -/

noncomputable def subCount (p n k : ℕ) : ℕ :=
  Nat.card {G : AddSubgroup (Fin n → ℤ) // G.index = p ^ k}

lemma subCount_zero (p k : ℕ) (hp : p.Prime) :
    subCount p 0 k = if k = 0 then 1 else 0 := by
  unfold subCount
  by_cases hk : k = 0
  · subst hk
    simp only [pow_zero, ↓reduceIte]
    haveI : Unique {G : AddSubgroup (Fin 0 → ℤ) // G.index = 1} :=
      { default := ⟨⊤, AddSubgroup.index_top⟩
        uniq := fun ⟨G, _⟩ => by
          apply Subtype.ext
          ext x
          exact ⟨fun _ => trivial, fun _ => by convert G.zero_mem⟩ }
    exact Nat.card_unique
  · simp only [hk, ↓reduceIte]
    haveI : IsEmpty {G : AddSubgroup (Fin 0 → ℤ) // G.index = p ^ k} :=
      ⟨fun ⟨G, hG⟩ => by
        have htop : G = ⊤ := by
          ext x
          exact ⟨fun _ => trivial, fun _ => by convert G.zero_mem⟩
        rw [htop, AddSubgroup.index_top] at hG
        have hgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk
        omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Every subgroup of `ℤ` of index `m > 0` is `AddSubgroup.zmultiples (m : ℤ)`. -/
lemma subgroup_int_eq_zmultiples_of_index (H : AddSubgroup ℤ) {m : ℕ} (hm : m ≠ 0)
    (hH : H.index = m) : H = AddSubgroup.zmultiples (m : ℤ) := by
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic H
  rw [← AddSubgroup.zmultiples_eq_closure] at hd
  have hd_idx : (AddSubgroup.zmultiples d).index = d.natAbs := Int.index_zmultiples d
  have h1 : AddSubgroup.zmultiples d = AddSubgroup.zmultiples (d.natAbs : ℤ) := by
    rcases Int.natAbs_eq d with h | h
    · rw [← h]
    · conv_lhs => rw [h]
      exact AddSubgroup.zmultiples_neg
  rw [hd] at hH ⊢
  rw [hd_idx] at hH
  rw [h1, hH]

/-- Projection index formula for `G : AddSubgroup (ℤ × (Fin n → ℤ))`. -/
lemma index_prod_eq_comap_mul_map {n : ℕ} (G : AddSubgroup (ℤ × (Fin n → ℤ))) :
    G.index = (G.comap (AddMonoidHom.inr ℤ (Fin n → ℤ))).index *
      (G.map (AddMonoidHom.fst ℤ (Fin n → ℤ))).index := by
  let π : ℤ × (Fin n → ℤ) →+ ℤ := AddMonoidHom.fst ℤ (Fin n → ℤ)
  let ι : (Fin n → ℤ) →+ ℤ × (Fin n → ℤ) := AddMonoidHom.inr ℤ (Fin n → ℤ)
  have hsup : G ⊔ π.ker = (G.map π).comap π := by
    ext ⟨a, b⟩
    simp only [AddSubgroup.mem_sup, AddSubgroup.mem_comap, AddSubgroup.mem_map,
      AddMonoidHom.mem_ker, π, AddMonoidHom.coe_fst]
    constructor
    · rintro ⟨⟨a₁, b₁⟩, h₁, ⟨a₂, b₂⟩, h₂, hEq⟩
      have ha : a₁ + a₂ = a := congrArg Prod.fst hEq
      have ha₂ : a₂ = 0 := h₂
      exact ⟨(a₁, b₁), h₁, by omega⟩
    · rintro ⟨⟨a₁, b₁⟩, h₁, ha⟩
      refine ⟨(a₁, b₁), h₁, (0, b - b₁), rfl, ?_⟩
      exact Prod.ext (by simpa using ha) (by simp)
  have hmap_idx : (G ⊔ π.ker).index = (G.map π).index := by
    rw [hsup]
    exact AddSubgroup.index_comap_of_surjective (G.map π) Prod.fst_surjective
  have hcomap_idx : (G ⊓ π.ker).relIndex π.ker = (G.comap ι).index := by
    let e : (Fin n → ℤ) ≃+ π.ker :=
      { toFun := fun b => ⟨(0, b), rfl⟩
        invFun := fun x => x.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨a, b⟩, h⟩ => by
          have ha : a = 0 := h
          subst ha; rfl
        map_add' := fun _ _ => rfl }
    have hmap_sub : (G.comap ι).map e.toAddMonoidHom = (G ⊓ π.ker).addSubgroupOf π.ker := by
      ext ⟨⟨a, b⟩, h⟩
      have ha : a = 0 := h
      subst ha
      simp only [AddSubgroup.mem_map, AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf,
        AddSubgroup.mem_inf, e, ι, AddMonoidHom.inr_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨b', hb', hEq⟩
        have hb : b' = b := congrArg (fun z : π.ker => z.1.2) hEq
        subst hb
        exact ⟨hb', rfl⟩
      · rintro ⟨hb, _⟩
        exact ⟨b, hb, rfl⟩
    have hidx := index_map_addEquiv e (G.comap ι)
    rw [hmap_sub] at hidx
    exact hidx
  have hrel : G.relIndex (G ⊔ π.ker) = (G ⊓ π.ker).relIndex π.ker :=
    relIndex_sup_eq_relIndex_inf G π.ker
  calc
    G.index = G.relIndex (G ⊔ π.ker) * (G ⊔ π.ker).index :=
      (AddSubgroup.relIndex_mul_index le_sup_left).symm
    _ = (G ⊓ π.ker).relIndex π.ker * (G.map π).index := by rw [hrel, hmap_idx]
    _ = (G.comap ι).index * (G.map π).index := by rw [hcomap_idx]

/-- Fiber bijection for fixed `G₀` and `d > 0`: subgroups `G ≤ ℤ × (Fin n → ℤ)` with
`G.comap inr = G₀` and `G.map fst = zmultiples d` biject with `(Fin n → ℤ) ⧸ G₀`. -/
noncomputable def fiberEquiv {n : ℕ} (G₀ : AddSubgroup (Fin n → ℤ)) (d : ℕ) (hd : d ≠ 0) :
    {G : AddSubgroup (ℤ × (Fin n → ℤ)) //
      G.comap (AddMonoidHom.inr ℤ (Fin n → ℤ)) = G₀ ∧
      G.map (AddMonoidHom.fst ℤ (Fin n → ℤ)) = AddSubgroup.zmultiples (d : ℤ)} ≃
      ((Fin n → ℤ) ⧸ G₀) := by
  let π : ℤ × (Fin n → ℤ) →+ ℤ := AddMonoidHom.fst ℤ (Fin n → ℤ)
  let ι : (Fin n → ℤ) →+ ℤ × (Fin n → ℤ) := AddMonoidHom.inr ℤ (Fin n → ℤ)
  let toFun : {G : AddSubgroup (ℤ × (Fin n → ℤ)) //
      G.comap ι = G₀ ∧ G.map π = AddSubgroup.zmultiples (d : ℤ)} → ((Fin n → ℤ) ⧸ G₀) :=
    fun G =>
      have hmem : (d : ℤ) ∈ G.1.map π := by
        rw [G.2.2]; exact AddSubgroup.mem_zmultiples (d : ℤ)
      QuotientAddGroup.mk (Classical.choose hmem).2
  let mkSub (v : Fin n → ℤ) : AddSubgroup (ℤ × (Fin n → ℤ)) :=
    { carrier := {x | ∃ t : ℤ, x.1 = t * (d : ℤ) ∧ x.2 - t • v ∈ G₀}
      add_mem' := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨t₁, ha₁, hb₁⟩ ⟨t₂, ha₂, hb₂⟩
        refine ⟨t₁ + t₂, by dsimp at ha₁ ha₂ ⊢; rw [ha₁, ha₂, add_mul], ?_⟩
        dsimp at hb₁ hb₂ ⊢
        have : b₁ + b₂ - (t₁ + t₂) • v = (b₁ - t₁ • v) + (b₂ - t₂ • v) := by
          rw [add_zsmul]; abel
        rw [this]
        exact G₀.add_mem hb₁ hb₂
      zero_mem' := ⟨0, by simp, by simp⟩
      neg_mem' := by
        rintro ⟨a, b⟩ ⟨t, ha, hb⟩
        refine ⟨-t, by dsimp at ha ⊢; rw [ha]; ring, ?_⟩
        dsimp at hb ⊢
        have : -b - (-t) • v = -(b - t • v) := by rw [neg_zsmul]; abel
        rw [this]
        exact G₀.neg_mem hb }
  have hmkSub_eq : ∀ v₁ v₂ : Fin n → ℤ,
      (QuotientAddGroup.mk v₁ : (Fin n → ℤ) ⧸ G₀) = QuotientAddGroup.mk v₂ →
      mkSub v₁ = mkSub v₂ := by
    intro v₁ v₂ hq
    have hdiff : v₁ - v₂ ∈ G₀ := by
      have := (QuotientAddGroup.eq).mp hq
      simpa [sub_eq_add_neg, add_comm] using G₀.neg_mem this
    ext ⟨a, b⟩
    simp only [mkSub, AddSubgroup.mem_mk]
    constructor <;> rintro ⟨t, ha, hb⟩ <;> refine ⟨t, ha, ?_⟩
    · have : b - t • v₂ = (b - t • v₁) + t • (v₁ - v₂) := by rw [smul_sub]; abel
      rw [this]; exact G₀.add_mem hb (G₀.zsmul_mem hdiff t)
    · have : b - t • v₁ = (b - t • v₂) - t • (v₁ - v₂) := by rw [smul_sub]; abel
      rw [this]; exact G₀.sub_mem hb (G₀.zsmul_mem hdiff t)
  have hmkSub_prop : ∀ v : Fin n → ℤ,
      (mkSub v).comap ι = G₀ ∧ (mkSub v).map π = AddSubgroup.zmultiples (d : ℤ) := by
    intro v
    constructor
    · ext b
      simp only [AddSubgroup.mem_comap, ι, AddMonoidHom.inr_apply, mkSub, AddSubgroup.mem_mk]
      constructor
      · rintro ⟨t, ht, hb⟩
        have ht0 : t = 0 := by
          have := mul_eq_zero.mp ht.symm
          exact this.resolve_right (Nat.cast_ne_zero.mpr hd)
        subst ht0; simpa using hb
      · intro hb
        exact ⟨0, by simp, by simpa using hb⟩
    · ext a
      simp only [AddSubgroup.mem_map, π, AddMonoidHom.coe_fst, mkSub, AddSubgroup.mem_mk,
        AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
      constructor
      · rintro ⟨⟨a', b'⟩, ⟨t, ha', _⟩, rfl⟩
        exact ⟨t, ha'.symm⟩
      · rintro ⟨t, rfl⟩
        exact ⟨(t * (d : ℤ), t • v), ⟨t, rfl, by simp⟩, rfl⟩
  let invFun' : ((Fin n → ℤ) ⧸ G₀) →
      {G : AddSubgroup (ℤ × (Fin n → ℤ)) //
        G.comap ι = G₀ ∧ G.map π = AddSubgroup.zmultiples (d : ℤ)} :=
    fun q => Quotient.liftOn' q (fun v => ⟨mkSub v, hmkSub_prop v⟩) (fun v₁ v₂ h => by
      apply Subtype.ext
      apply hmkSub_eq
      exact Quotient.sound' h)
  refine ⟨toFun, invFun', ?_, ?_⟩
  · rintro ⟨G, hG₀, hG₁⟩
    apply Subtype.ext
    have hmem : (d : ℤ) ∈ G.map π := by
      rw [hG₁]; exact AddSubgroup.mem_zmultiples (d : ℤ)
    set x₀ := Classical.choose hmem
    have hx₀_mem : x₀ ∈ G := (Classical.choose_spec hmem).1
    have hx₀_fst : x₀.1 = (d : ℤ) := (Classical.choose_spec hmem).2
    change mkSub x₀.2 = G
    ext ⟨a, b⟩
    simp only [mkSub, AddSubgroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · rintro ⟨t, rfl, hb⟩
      have h1 : (0, b - t • x₀.2) ∈ G := by
        rw [← hG₀] at hb; exact hb
      have h2 : t • x₀ ∈ G := G.zsmul_mem hx₀_mem t
      have hsum : (0, b - t • x₀.2) + t • x₀ = (t * (d : ℤ), b) := by
        ext
        · simp [hx₀_fst, zsmul_eq_mul]
        · simp
      rw [← hsum]
      exact G.add_mem h1 h2
    · intro hab
      have ha_mem : a ∈ AddSubgroup.zmultiples (d : ℤ) := by
        rw [← hG₁]; exact ⟨(a, b), hab, rfl⟩
      obtain ⟨t, ht⟩ := AddSubgroup.mem_zmultiples_iff.mp ha_mem
      refine ⟨t, by simpa [zsmul_eq_mul] using ht.symm, ?_⟩
      rw [← hG₀]
      have hsub : (a, b) - t • x₀ ∈ G := G.sub_mem hab (G.zsmul_mem hx₀_mem t)
      have hEq : (a, b) - t • x₀ = (0, b - t • x₀.2) := by
        ext
        · simp [hx₀_fst, ← ht, zsmul_eq_mul]
        · simp
      rw [hEq] at hsub
      exact hsub
  · intro q
    refine Quotient.inductionOn' q fun v => ?_
    change toFun ⟨mkSub v, hmkSub_prop v⟩ = QuotientAddGroup.mk v
    simp only [toFun]
    have hmem : (d : ℤ) ∈ (mkSub v).map π := by
      rw [(hmkSub_prop v).2]; exact AddSubgroup.mem_zmultiples (d : ℤ)
    set x₀ := Classical.choose hmem
    have hx₀_mem : x₀ ∈ mkSub v := (Classical.choose_spec hmem).1
    have hx₀_fst : x₀.1 = (d : ℤ) := (Classical.choose_spec hmem).2
    rcases hx₀_mem with ⟨t, ht, hbv⟩
    have ht1 : t = 1 := by
      have : (t - 1) * (d : ℤ) = 0 := by linarith
      have := mul_eq_zero.mp this
      linarith [this.resolve_right (Nat.cast_ne_zero.mpr hd)]
    subst ht1
    rw [one_zsmul] at hbv
    rw [QuotientAddGroup.eq]
    simpa [sub_eq_add_neg, add_comm] using G₀.neg_mem hbv

/-- Recurrence: `subCount p (n + 1) k = ∑ i ∈ Finset.range (k + 1), subCount p n i * p ^ i`. -/
lemma subCount_succ (p n k : ℕ) (hp : p.Prime) :
    subCount p (n + 1) k = ∑ i ∈ Finset.range (k + 1), subCount p n i * p ^ i := by
  -- First transfer `Fin (n + 1) → ℤ` to `ℤ × (Fin n → ℤ)` via `eProd`
  let eProd : (Fin (n + 1) → ℤ) ≃+ (ℤ × (Fin n → ℤ)) :=
    { toFun := fun x => (x 0, fun i => x i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun x => by ext i; refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun ⟨a, b⟩ => by ext <;> simp
      map_add' := fun x y => by ext <;> simp }
  have hcard_eq : subCount p (n + 1) k =
      Nat.card {G : AddSubgroup (ℤ × (Fin n → ℤ)) // G.index = p ^ k} := by
    unfold subCount
    refine Nat.card_congr
      { toFun := fun ⟨G, hG⟩ => ⟨G.map eProd.toAddMonoidHom, by rw [index_map_addEquiv, hG]⟩
        invFun := fun ⟨G, hG⟩ => ⟨G.map eProd.symm.toAddMonoidHom, by rw [index_map_addEquiv, hG]⟩
        left_inv := fun ⟨G, _⟩ => by
          apply Subtype.ext; ext x
          simp [AddSubgroup.mem_map]
        right_inv := fun ⟨G, _⟩ => by
          apply Subtype.ext; ext ⟨a, b⟩
          simp [AddSubgroup.mem_map] }
  rw [hcard_eq]
  let π : ℤ × (Fin n → ℤ) →+ ℤ := AddMonoidHom.fst ℤ (Fin n → ℤ)
  let ι : (Fin n → ℤ) →+ ℤ × (Fin n → ℤ) := AddMonoidHom.inr ℤ (Fin n → ℤ)
  -- Partition by `i ∈ Fin (k + 1)` where `(G.comap ι).index = p ^ i` and `G₀ = G.comap ι`
  let T := Σ (i : Fin (k + 1)) (G₀ : {G₀ : AddSubgroup (Fin n → ℤ) // G₀.index = p ^ (i : ℕ)}),
    {G : AddSubgroup (ℤ × (Fin n → ℤ)) //
      G.comap ι = G₀.1 ∧ G.map π = AddSubgroup.zmultiples ((p ^ (k - (i : ℕ)) : ℕ) : ℤ)}
  have hEquiv : {G : AddSubgroup (ℤ × (Fin n → ℤ)) // G.index = p ^ k} ≃ T :=
    { toFun := fun ⟨G, hG⟩ =>
        have hmul : (G.comap ι).index * (G.map π).index = p ^ k := by
          rw [← index_prod_eq_comap_mul_map G, hG]
        have hdvd : (G.comap ι).index ∣ p ^ k := ⟨_, hmul.symm⟩
        have hex : ∃ i ≤ k, (G.comap ι).index = p ^ i :=
          (Nat.dvd_prime_pow hp).mp hdvd
        let i : ℕ := Classical.choose hex
        have hi_le : i ≤ k := (Classical.choose_spec hex).1
        have hi_eq : (G.comap ι).index = p ^ i := (Classical.choose_spec hex).2
        have hmap_idx : (G.map π).index = p ^ (k - i) := by
          have hpi_ne : p ^ i ≠ 0 := pow_ne_zero i hp.ne_zero
          rw [hi_eq] at hmul
          have hpow : p ^ i * p ^ (k - i) = p ^ k := by
            rw [← pow_add, Nat.add_sub_of_le hi_le]
          exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hpi_ne) (hmul.trans hpow.symm)
        have hmap_eq : G.map π = AddSubgroup.zmultiples ((p ^ (k - i) : ℕ) : ℤ) :=
          subgroup_int_eq_zmultiples_of_index (G.map π) (pow_ne_zero _ hp.ne_zero) hmap_idx
        ⟨⟨i, Nat.lt_succ_of_le hi_le⟩, ⟨G.comap ι, hi_eq⟩, ⟨G, rfl, hmap_eq⟩⟩
      invFun := fun ⟨i, G₀, ⟨G, hG₀, hG₁⟩⟩ =>
        ⟨G, by
          rw [index_prod_eq_comap_mul_map G, hG₀, G₀.2, hG₁, Int.index_zmultiples]
          simp only [Int.natAbs_natCast]
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]⟩
      left_inv := fun ⟨G, _⟩ => by rfl
      right_inv := fun ⟨⟨iv, hiv⟩, ⟨G₀, hG₀⟩, ⟨G, hcomap, hmap⟩⟩ => by
        have hmul : (G.comap ι).index * (G.map π).index = p ^ k := by
          rw [hcomap, hG₀, hmap, Int.index_zmultiples]
          simp only [Int.natAbs_natCast]
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hiv)]
        have hex : ∃ j ≤ k, (G.comap ι).index = p ^ j :=
          (Nat.dvd_prime_pow hp).mp ⟨_, hmul.symm⟩
        have hj : Classical.choose hex = iv := by
          have h1 : p ^ (Classical.choose hex) = p ^ iv := by
            rw [← (Classical.choose_spec hex).2, hcomap, hG₀]
          exact Nat.pow_right_injective hp.two_le h1
        refine Sigma.ext (Fin.ext hj) ?_
        dsimp only at hj ⊢
        subst hj
        simp only [heq_eq_eq]
        refine Sigma.ext (Subtype.ext hcomap) ?_
        exact subtype_heq _ _ (by funext G'; simp [hcomap]) }
  rw [Nat.card_congr hEquiv]
  -- Compute Nat.card T using Nat.card_sigma
  have : ∀ i : Fin (k + 1), Finite {G₀ : AddSubgroup (Fin n → ℤ) // G₀.index = p ^ (i : ℕ)} :=
    fun i => finite_subgroups_of_index (pow_ne_zero _ hp.ne_zero)
  have : ∀ (i : Fin (k + 1)) (G₀ : {G₀ : AddSubgroup (Fin n → ℤ) // G₀.index = p ^ (i : ℕ)}),
      Finite {G : AddSubgroup (ℤ × (Fin n → ℤ)) //
        G.comap ι = G₀.1 ∧ G.map π = AddSubgroup.zmultiples ((p ^ (k - (i : ℕ)) : ℕ) : ℤ)} :=
    fun i G₀ => by
      have : Finite ((Fin n → ℤ) ⧸ G₀.1) :=
        Nat.finite_of_card_ne_zero (by
          change G₀.1.index ≠ 0; rw [G₀.2]; exact pow_ne_zero _ hp.ne_zero)
      exact Finite.of_equiv _ (fiberEquiv G₀.1 (p ^ (k - (i : ℕ))) (pow_ne_zero _ hp.ne_zero)).symm
  rw [Nat.card_sigma]
  rw [← Fin.sum_univ_eq_sum_range (fun i => subCount p n i * p ^ i) (k + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  letI : Fintype {G₀ : AddSubgroup (Fin n → ℤ) // G₀.index = p ^ (i : ℕ)} :=
    Fintype.ofFinite _
  rw [Nat.card_sigma]
  have hfib : ∀ G₀ : {G₀ : AddSubgroup (Fin n → ℤ) // G₀.index = p ^ (i : ℕ)},
      Nat.card {G : AddSubgroup (ℤ × (Fin n → ℤ)) //
        G.comap ι = G₀.1 ∧ G.map π = AddSubgroup.zmultiples ((p ^ (k - (i : ℕ)) : ℕ) : ℤ)} =
      p ^ (i : ℕ) := fun G₀ => by
    rw [Nat.card_congr (fiberEquiv G₀.1 (p ^ (k - (i : ℕ))) (pow_ne_zero _ hp.ne_zero))]
    exact G₀.2
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rfl

/-! ### Power series generating function `P p n = 1 / F p n` -/

noncomputable def P (p n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (subCount p n k : ℚ)

/-- Scaling a power series by `c`: `coeff k (scale c f) = coeff k f * c ^ k`. -/
noncomputable def scalePS (c : ℚ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => PowerSeries.coeff k f * c ^ k

lemma coeff_scalePS (c : ℚ) (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (scalePS c f) = PowerSeries.coeff k f * c ^ k := by
  simp [scalePS]

lemma scalePS_one (c : ℚ) : scalePS c 1 = 1 := by
  ext k
  rw [coeff_scalePS]
  cases k <;> simp

lemma scalePS_mul (c : ℚ) (f g : PowerSeries ℚ) :
    scalePS c (f * g) = scalePS c f * scalePS c g := by
  ext k
  rw [coeff_scalePS, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [coeff_scalePS, coeff_scalePS]
  have hpow : c ^ i * c ^ (k - i) = c ^ k := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  calc
    PowerSeries.coeff i f * PowerSeries.coeff (k - i) g * c ^ k
        = PowerSeries.coeff i f * PowerSeries.coeff (k - i) g * (c ^ i * c ^ (k - i)) := by rw [hpow]
    _ = PowerSeries.coeff i f * c ^ i * (PowerSeries.coeff (k - i) g * c ^ (k - i)) := by ring

lemma scalePS_F (p n : ℕ) :
    (↑(F p (n + 1)) : PowerSeries ℚ) =
      (1 - PowerSeries.X) * scalePS (p : ℚ) (↑(F p n) : PowerSeries ℚ) := by
  -- First show F p (n + 1) = (1 - X) * ∏ i ∈ range n, (1 - p^(i+1) X)
  have hF : F p (n + 1) = (1 - Polynomial.X) *
      ∏ i ∈ Finset.range n, (1 - Polynomial.C ((p ^ (i + 1) : ℕ) : ℚ) * Polynomial.X) := by
    unfold F
    rw [Finset.prod_range_succ']
    simp [mul_comm]
  rw [hF, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
  clear hF
  congr 1
  -- Show scalePS p (↑(F p n)) = ↑(∏ i ∈ range n, (1 - C (p^(i+1)) * X))
  unfold F
  induction n with
  | zero => simp [scalePS_one]
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.coe_mul, Polynomial.coe_mul,
      scalePS_mul, ih]
    congr 1
    ext k
    rw [coeff_scalePS, Polynomial.coeff_coe, Polynomial.coeff_coe]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    cases k with
    | zero => simp
    | succ k' =>
      cases k' with
      | zero => simp [pow_succ, mul_comm]
      | succ k'' => simp

lemma one_sub_X_mul_P_succ (p n : ℕ) (hp : p.Prime) :
    (1 - PowerSeries.X) * P p (n + 1) = scalePS (p : ℚ) (P p n) := by
  ext k
  rw [sub_mul, one_mul, map_sub, coeff_scalePS]
  cases k with
  | zero =>
    simp [P, subCount_succ p n 0 hp]
  | succ k' =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [P, PowerSeries.coeff_mk]
    rw [subCount_succ p n (k' + 1) hp, subCount_succ p n k' hp, Finset.sum_range_succ]
    push_cast
    ring

lemma F_mul_P (p n : ℕ) (hp : p.Prime) :
    (↑(F p n) : PowerSeries ℚ) * P p n = 1 := by
  induction n with
  | zero =>
    ext k
    simp only [F, Finset.range_zero, Finset.prod_empty, Polynomial.coe_one, one_mul, P,
      PowerSeries.coeff_mk, subCount_zero p k hp]
    cases k <;> simp
  | succ m ih =>
    calc
      (↑(F p (m + 1)) : PowerSeries ℚ) * P p (m + 1)
          = scalePS (p : ℚ) (↑(F p m) : PowerSeries ℚ) * ((1 - PowerSeries.X) * P p (m + 1)) := by
            rw [scalePS_F]; ring
      _ = scalePS (p : ℚ) (↑(F p m) : PowerSeries ℚ) * scalePS (p : ℚ) (P p m) := by
            rw [one_sub_X_mul_P_succ p m hp]
      _ = scalePS (p : ℚ) ((↑(F p m) : PowerSeries ℚ) * P p m) := (scalePS_mul _ _ _).symm
      _ = 1 := by rw [ih, scalePS_one]

lemma P_eq_invOfUnit_F (p n : ℕ) (hp : p.Prime) :
    P p n = PowerSeries.invOfUnit (↑(F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero) := by
  have hct : PowerSeries.constantCoeff (↑(F p n) : PowerSeries ℚ) = (Units.mk0 1 one_ne_zero : ℚˣ) := by
    rw [Polynomial.constantCoeff_coe]
    change (F p n).coeff 0 = 1
    rw [Polynomial.coeff_zero_eq_eval_zero, F, Polynomial.eval_prod]
    simp
  have hinv : (↑(F p n) : PowerSeries ℚ) *
      PowerSeries.invOfUnit (↑(F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero) = 1 :=
    PowerSeries.mul_invOfUnit (↑(F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero) hct
  calc
    P p n = 1 * P p n := (one_mul _).symm
    _ = ((↑(F p n) : PowerSeries ℚ) *
          PowerSeries.invOfUnit (↑(F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero)) * P p n := by
          rw [hinv]
    _ = PowerSeries.invOfUnit (↑(F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero) *
          ((↑(F p n) : PowerSeries ℚ) * P p n) := by ring
    _ = PowerSeries.invOfUnit (↑(F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero) := by
          rw [F_mul_P p n hp, mul_one]

/-! ### Squaring substitution `sqPS : f(x) ↦ f(x²)` -/

noncomputable def sqPS (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k % 2 = 0 then PowerSeries.coeff (k / 2) f else 0

lemma coeff_sqPS (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (sqPS f) = if k % 2 = 0 then PowerSeries.coeff (k / 2) f else 0 := by
  simp [sqPS]

lemma sqPS_one : sqPS 1 = 1 := by
  ext k
  rw [coeff_sqPS]
  cases k with
  | zero => simp
  | succ k' =>
    split_ifs with h
    · have : (k' + 1) / 2 ≠ 0 := by omega
      simp [this]
    · simp

lemma sqPS_mul (f g : PowerSeries ℚ) : sqPS (f * g) = sqPS f * sqPS g := by
  ext k
  rw [coeff_sqPS]
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun i => i % 2 = 0)]
    have hodd : ∑ i ∈ (Finset.range (k + 1)).filter (fun i => ¬ i % 2 = 0),
        PowerSeries.coeff i (sqPS f) * PowerSeries.coeff (k - i) (sqPS g) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_filter] at hi
      simp [coeff_sqPS, hi.2]
    rw [hodd, add_zero]
    refine Finset.sum_bij (fun i _ => 2 * i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h; omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      have hsub : (k - 2 * i) % 2 = 0 := by omega
      have hdiv : (k - 2 * i) / 2 = k / 2 - i := by omega
      simp [coeff_sqPS, hsub, hdiv]
  · simp only [hk, ↓reduceIte]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [coeff_sqPS, coeff_sqPS]
    split_ifs with h1 h2
    · omega
    · ring
    · ring
    · ring

lemma sqPS_coe_poly (q : Polynomial ℚ) :
    sqPS (↑q : PowerSeries ℚ) = (↑(q.comp (Polynomial.X ^ 2)) : PowerSeries ℚ) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coe_add, Polynomial.coe_add, ← ih₁, ← ih₂]
    ext k; simp [coeff_sqPS]; split_ifs <;> simp
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← pow_mul]
    ext k
    rw [coeff_sqPS, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_monomial]
    split_ifs with h1 h2 h3
    · rfl
    · omega
    · omega
    · rfl
    · omega
    · rfl

/-! ### Grouping ordered pairs `(G, H)` by `S = G ⊔ H` -/

noncomputable def coprimeCount (p n k : ℕ) : ℕ :=
  Nat.card {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
    GH.1 ⊔ GH.2 = ⊤ ∧ (GH.1 ⊓ GH.2).index = p ^ k}

noncomputable def interCount (p n k : ℕ) : ℕ :=
  Nat.card {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
    (GH.1 ⊓ GH.2).index = p ^ k}

/-- For any finite-index subgroup `S ≤ Fin n → ℤ`, the set of pairs `(G, H)` with `G ⊔ H = S`
and `(G ⊓ H).relIndex S = p ^ m` has cardinality `coprimeCount p n m`. -/
lemma card_pairs_with_sup {p n m : ℕ} (S : AddSubgroup (Fin n → ℤ)) (hS : S.index ≠ 0) :
    Nat.card {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
      GH.1 ⊔ GH.2 = S ∧ (GH.1 ⊓ GH.2).relIndex S = p ^ m} =
    coprimeCount p n m := by
  obtain ⟨e⟩ := nonempty_addEquiv_of_index_ne_zero S hS
  -- Map `G ≤ S` to `G' = (G.addSubgroupOf S).map e ≤ Fin n → ℤ`
  let φ : {G : AddSubgroup (Fin n → ℤ) // G ≤ S} ≃ AddSubgroup (Fin n → ℤ) :=
    { toFun := fun G => (G.1.addSubgroupOf S).map e.toAddMonoidHom
      invFun := fun G' => ⟨(G'.map e.symm.toAddMonoidHom).map S.subtype, by
        rintro x ⟨y, _, rfl⟩; exact y.2⟩
      left_inv := fun ⟨G, hGS⟩ => by
        apply Subtype.ext; ext x
        simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_subtype]
        constructor
        · rintro ⟨y, ⟨z, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
          simpa using hw
        · intro hx
          exact ⟨⟨x, hGS hx⟩, ⟨e ⟨x, hGS hx⟩, ⟨⟨x, hGS hx⟩, hx, rfl⟩, e.symm_apply_apply _⟩, rfl⟩
      right_inv := fun G' => by
        ext y
        simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_subtype]
        constructor
        · rintro ⟨x, ⟨z, ⟨w, hw, hzw⟩, hzx⟩, rfl⟩
          have : x = z := Subtype.ext hzx.symm
          simpa [this, ← hzw] using hw
        · intro hy
          exact ⟨e.symm y, ⟨e.symm y, ⟨y, hy, rfl⟩, rfl⟩, e.apply_symm_apply y⟩ }
  have hφ_inf : ∀ G₁ G₂ : {G : AddSubgroup (Fin n → ℤ) // G ≤ S},
      φ ⟨G₁.1 ⊓ G₂.1, inf_le_left.trans G₁.2⟩ = φ G₁ ⊓ φ G₂ := by
    intro G₁ G₂
    ext y
    simp only [φ, Equiv.coe_fn_mk, AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf,
      AddSubgroup.mem_inf]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨x, h1, rfl⟩, ⟨x, h2, rfl⟩⟩
    · rintro ⟨⟨x₁, h1, hx1⟩, ⟨x₂, h2, hx2⟩⟩
      have hx : x₁ = x₂ := e.injective (hx1.trans hx2.symm)
      subst hx
      exact ⟨x₁, ⟨h1, h2⟩, hx1⟩
  have hφ_sup : ∀ G₁ G₂ : {G : AddSubgroup (Fin n → ℤ) // G ≤ S},
      (G₁.1 ⊔ G₂.1 = S ↔ φ G₁ ⊔ φ G₂ = ⊤) := by
    intro G₁ G₂
    constructor
    · intro hsup
      rw [eq_top_iff]
      intro y _
      have hy : (e.symm y : Fin n → ℤ) ∈ G₁.1 ⊔ G₂.1 := by
        rw [hsup]; exact (e.symm y).2
      rcases AddSubgroup.mem_sup.mp hy with ⟨a, ha, b, hb, hab⟩
      have ha' : e ⟨a, G₁.2 ha⟩ ∈ φ G₁ := ⟨⟨a, G₁.2 ha⟩, ha, rfl⟩
      have hb' : e ⟨b, G₂.2 hb⟩ ∈ φ G₂ := ⟨⟨b, G₂.2 hb⟩, hb, rfl⟩
      have hsum : e ⟨a, G₁.2 ha⟩ + e ⟨b, G₂.2 hb⟩ = y := by
        rw [← map_add]
        have : (⟨a, G₁.2 ha⟩ : S) + ⟨b, G₂.2 hb⟩ = e.symm y := Subtype.ext hab
        rw [this, e.apply_symm_apply]
      rw [← hsum]
      exact AddSubgroup.add_mem_sup ha' hb'
    · intro hsup
      apply le_antisymm (sup_le G₁.2 G₂.2)
      intro x hxS
      have hy : e ⟨x, hxS⟩ ∈ φ G₁ ⊔ φ G₂ := by rw [hsup]; trivial
      rcases AddSubgroup.mem_sup.mp hy with ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, huv⟩
      have hsum : a + b = ⟨x, hxS⟩ := e.injective (by simpa [map_add] using huv)
      have : (a : Fin n → ℤ) + (b : Fin n → ℤ) = x := congrArg Subtype.val hsum
      rw [← this]
      exact AddSubgroup.add_mem_sup ha hb
  have hφ_idx : ∀ G : {G : AddSubgroup (Fin n → ℤ) // G ≤ S},
      G.1.relIndex S = (φ G).index := fun G => by
    change (G.1.addSubgroupOf S).index = ((G.1.addSubgroupOf S).map e.toAddMonoidHom).index
    exact (index_map_addEquiv e (G.1.addSubgroupOf S)).symm
  unfold coprimeCount
  refine Nat.card_congr
    { toFun := fun ⟨⟨G, H⟩, hsup, hidx⟩ =>
        let G' : {K : AddSubgroup (Fin n → ℤ) // K ≤ S} := ⟨G, le_sup_left.trans hsup.le⟩
        let H' : {K : AddSubgroup (Fin n → ℤ) // K ≤ S} := ⟨H, le_sup_right.trans hsup.le⟩
        ⟨(φ G', φ H'), (hφ_sup G' H').mp hsup, by
          rw [← hφ_inf G' H', ← hφ_idx ⟨G ⊓ H, inf_le_left.trans G'.2⟩, hidx]⟩
      invFun := fun ⟨⟨G₁, H₁⟩, hsup, hidx⟩ =>
        let G' := φ.symm G₁
        let H' := φ.symm H₁
        ⟨(G'.1, H'.1), (hφ_sup G' H').mpr (by simpa [G', H'] using hsup), by
          have h1 := hφ_idx ⟨G'.1 ⊓ H'.1, inf_le_left.trans G'.2⟩
          rw [hφ_inf G' H'] at h1
          rw [h1]
          simpa [G', H'] using hidx⟩
      left_inv := fun ⟨⟨G, H⟩, hsup, _⟩ => by
        apply Subtype.ext; ext1 <;> dsimp
        · exact congrArg Subtype.val (φ.symm_apply_apply ⟨G, le_sup_left.trans hsup.le⟩)
        · exact congrArg Subtype.val (φ.symm_apply_apply ⟨H, le_sup_right.trans hsup.le⟩)
      right_inv := fun ⟨⟨G₁, H₁⟩, _, _⟩ => by
        apply Subtype.ext; ext1 <;> dsimp
        · exact φ.apply_symm_apply G₁
        · exact φ.apply_symm_apply H₁ }

/-- Finiteness of `{GH | GH.1 ⊔ GH.2 = S ∧ (GH.1 ⊓ GH.2).relIndex S = m}` for `S.index ≠ 0` and `m ≠ 0`. -/
lemma finite_pairs_with_sup {n m : ℕ} (S : AddSubgroup (Fin n → ℤ)) (hS : S.index ≠ 0) (hm : m ≠ 0) :
    Finite {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
      GH.1 ⊔ GH.2 = S ∧ (GH.1 ⊓ GH.2).relIndex S = m} := by
  -- Both GH.1 and GH.2 have index dividing m * S.index, so they contain (m * S.index) • ⊤
  have hM : m * S.index ≠ 0 := mul_ne_zero hm hS
  haveI : NeZero (m * S.index) := ⟨hM⟩
  let π : (Fin n → ℤ) →+ (Fin n → ZMod (m * S.index)) :=
    { toFun := fun x i => (x i : ZMod (m * S.index))
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
  have hker : ∀ x, π x = 0 → ∃ y : Fin n → ℤ, (m * S.index) • y = x := by
    intro x hx
    have hdiv : ∀ i, ((m * S.index : ℕ) : ℤ) ∣ x i := fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) (m * S.index)).mp (congrFun hx i)
    choose y hy using hdiv
    exact ⟨y, by ext i; simp [hy i, mul_comm]⟩
  have hmem_of_le : ∀ {K : AddSubgroup (Fin n → ℤ)}, K.index ∣ m * S.index →
      ∀ x, x ∈ K ↔ π x ∈ (K.map π : Set (Fin n → ZMod (m * S.index))) := by
    intro K hdvd x
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨z, hz⟩ := hker (x - y) (by simp [map_sub, hyx])
      obtain ⟨q, hq⟩ := hdvd
      have hK_ne : K.index ≠ 0 := fun h0 => by rw [h0, zero_mul] at hq; exact hM hq
      have hkz : (m * S.index) • z ∈ K := by
        rw [hq, mul_nsmul]
        exact K.nsmul_mem (index_nsmul_mem K hK_ne z) q
      rw [hz] at hkz
      have : x = (x - y) + y := by abel
      rw [this]
      exact K.add_mem hkz hy
  refine Finite.of_injective
    (fun GH : {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
        GH.1 ⊔ GH.2 = S ∧ (GH.1 ⊓ GH.2).relIndex S = m} =>
      ((GH.1.1.map π : Set (Fin n → ZMod (m * S.index))),
       (GH.1.2.map π : Set (Fin n → ZMod (m * S.index))))) ?_
  intro A B hEq
  dsimp only at hEq
  have hdvdA : (A.1.1 ⊓ A.1.2).index = m * S.index := by
    have hle : A.1.1 ⊓ A.1.2 ≤ S := inf_le_left.trans (le_sup_left.trans A.2.1.le)
    rw [← AddSubgroup.relIndex_mul_index hle, A.2.2]
  have hdvdB : (B.1.1 ⊓ B.1.2).index = m * S.index := by
    have hle : B.1.1 ⊓ B.1.2 ≤ S := inf_le_left.trans (le_sup_left.trans B.2.1.le)
    rw [← AddSubgroup.relIndex_mul_index hle, B.2.2]
  have hA1 : A.1.1.index ∣ m * S.index := hdvdA ▸ AddSubgroup.index_dvd_of_le inf_le_left
  have hA2 : A.1.2.index ∣ m * S.index := hdvdA ▸ AddSubgroup.index_dvd_of_le inf_le_right
  have hB1 : B.1.1.index ∣ m * S.index := hdvdB ▸ AddSubgroup.index_dvd_of_le inf_le_left
  have hB2 : B.1.2.index ∣ m * S.index := hdvdB ▸ AddSubgroup.index_dvd_of_le inf_le_right
  rcases Prod.mk.inj hEq with ⟨hEq1, hEq2⟩
  apply Subtype.ext
  ext1
  · ext x; rw [hmem_of_le hA1, hmem_of_le hB1, hEq1]
  · ext x; rw [hmem_of_le hA2, hmem_of_le hB2, hEq2]

/-- Identity 1: `interCount p n k = ∑ j ∈ range (k + 1), subCount p n j * coprimeCount p n (k - j)`. -/
lemma interCount_eq_sum (p n k : ℕ) (hp : p.Prime) :
    interCount p n k = ∑ j ∈ Finset.range (k + 1), subCount p n j * coprimeCount p n (k - j) := by
  let T := Σ (j : Fin (k + 1)) (S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ (j : ℕ)}),
    {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
      GH.1 ⊔ GH.2 = S.1 ∧ (GH.1 ⊓ GH.2).relIndex S.1 = p ^ (k - (j : ℕ))}
  have hEquiv : {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
      (GH.1 ⊓ GH.2).index = p ^ k} ≃ T :=
    { toFun := fun ⟨GH, hGH⟩ =>
        have hle : GH.1 ⊓ GH.2 ≤ GH.1 ⊔ GH.2 := inf_le_sup
        have hmul : (GH.1 ⊓ GH.2).relIndex (GH.1 ⊔ GH.2) * (GH.1 ⊔ GH.2).index = p ^ k := by
          rw [AddSubgroup.relIndex_mul_index hle, hGH]
        have hex : ∃ j ≤ k, (GH.1 ⊔ GH.2).index = p ^ j :=
          (Nat.dvd_prime_pow hp).mp ⟨_, by rw [mul_comm, hmul]⟩
        let j : ℕ := Classical.choose hex
        have hj_le : j ≤ k := (Classical.choose_spec hex).1
        have hj_eq : (GH.1 ⊔ GH.2).index = p ^ j := (Classical.choose_spec hex).2
        have hrel : (GH.1 ⊓ GH.2).relIndex (GH.1 ⊔ GH.2) = p ^ (k - j) := by
          rw [hj_eq] at hmul
          have hpow : p ^ (k - j) * p ^ j = p ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hj_le]
          exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (pow_ne_zero j hp.ne_zero))
            (hmul.trans hpow.symm)
        ⟨⟨j, Nat.lt_succ_of_le hj_le⟩, ⟨GH.1 ⊔ GH.2, hj_eq⟩, ⟨GH, rfl, hrel⟩⟩
      invFun := fun ⟨j, S, ⟨GH, hsup, hrel⟩⟩ =>
        ⟨GH, by
          have hle : GH.1 ⊓ GH.2 ≤ S.1 := inf_le_sup.trans hsup.le
          rw [← AddSubgroup.relIndex_mul_index hle, hrel, S.2, ← pow_add,
            Nat.sub_add_cancel (Nat.le_of_lt_succ j.2)]⟩
      left_inv := fun ⟨GH, _⟩ => rfl
      right_inv := fun ⟨⟨jv, hjv⟩, ⟨S, hS⟩, ⟨GH, hsup, hrel⟩⟩ => by
        have hmul : (GH.1 ⊓ GH.2).relIndex (GH.1 ⊔ GH.2) * (GH.1 ⊔ GH.2).index = p ^ k := by
          rw [hsup, hrel, hS, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ hjv)]
        have hex : ∃ j' ≤ k, (GH.1 ⊔ GH.2).index = p ^ j' :=
          (Nat.dvd_prime_pow hp).mp ⟨_, by rw [mul_comm, hmul]⟩
        have hj : Classical.choose hex = jv := by
          have h1 : p ^ (Classical.choose hex) = p ^ jv := by
            rw [← (Classical.choose_spec hex).2, hsup, hS]
          exact Nat.pow_right_injective hp.two_le h1
        refine Sigma.ext (Fin.ext hj) ?_
        dsimp only at hj ⊢
        subst hj
        simp only [heq_eq_eq]
        refine Sigma.ext (Subtype.ext hsup) ?_
        exact subtype_heq _ _ (by funext GH'; simp [hsup]) }
  unfold interCount
  rw [Nat.card_congr hEquiv]
  have : ∀ j : Fin (k + 1), Finite {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ (j : ℕ)} :=
    fun j => finite_subgroups_of_index (pow_ne_zero _ hp.ne_zero)
  have : ∀ (j : Fin (k + 1)) (S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ (j : ℕ)}),
      Finite {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
        GH.1 ⊔ GH.2 = S.1 ∧ (GH.1 ⊓ GH.2).relIndex S.1 = p ^ (k - (j : ℕ))} :=
    fun j S => finite_pairs_with_sup S.1 (S.2.symm ▸ pow_ne_zero _ hp.ne_zero)
      (pow_ne_zero _ hp.ne_zero)
  rw [Nat.card_sigma, ← Fin.sum_univ_eq_sum_range (fun j => subCount p n j * coprimeCount p n (k - j)) (k + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  letI : Fintype {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ (j : ℕ)} :=
    Fintype.ofFinite _
  rw [Nat.card_sigma]
  have hfib : ∀ S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ (j : ℕ)},
      Nat.card {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
        GH.1 ⊔ GH.2 = S.1 ∧ (GH.1 ⊓ GH.2).relIndex S.1 = p ^ (k - (j : ℕ))} =
      coprimeCount p n (k - (j : ℕ)) :=
    fun S => card_pairs_with_sup S.1 (S.2.symm ▸ pow_ne_zero _ hp.ne_zero)
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rfl

/-- Identity 2: counting `{GH | GH.1.index * GH.2.index = p ^ k}` in two ways. -/
lemma prod_index_count_eq (p n k : ℕ) (hp : p.Prime) :
    ∑ a ∈ Finset.range (k + 1), subCount p n a * subCount p n (k - a) =
    ∑ j ∈ Finset.range (k / 2 + 1), subCount p n j * coprimeCount p n (k - 2 * j) := by
  let M := {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
    GH.1.index * GH.2.index = p ^ k}
  -- Way 1: group M by (G.index, H.index) = (p^a, p^(k-a))
  let T1 := Σ (a : Fin (k + 1)),
    {G : AddSubgroup (Fin n → ℤ) // G.index = p ^ (a : ℕ)} ×
    {H : AddSubgroup (Fin n → ℤ) // H.index = p ^ (k - (a : ℕ))}
  have hE1 : M ≃ T1 :=
    { toFun := fun ⟨⟨G, H⟩, hGH⟩ =>
        have hex : ∃ a ≤ k, G.index = p ^ a :=
          (Nat.dvd_prime_pow hp).mp ⟨_, hGH.symm⟩
        let a : ℕ := Classical.choose hex
        have ha_le : a ≤ k := (Classical.choose_spec hex).1
        have ha_eq : G.index = p ^ a := (Classical.choose_spec hex).2
        have hH : H.index = p ^ (k - a) := by
          rw [ha_eq] at hGH
          have hpow : p ^ a * p ^ (k - a) = p ^ k := by
            rw [← pow_add, Nat.add_sub_of_le ha_le]
          exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero a hp.ne_zero))
            (hGH.trans hpow.symm)
        ⟨⟨a, Nat.lt_succ_of_le ha_le⟩, ⟨G, ha_eq⟩, ⟨H, hH⟩⟩
      invFun := fun ⟨a, ⟨G, hG⟩, ⟨H, hH⟩⟩ =>
        ⟨(G, H), by rw [hG, hH, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ a.2)]⟩
      left_inv := fun ⟨⟨G, H⟩, _⟩ => rfl
      right_inv := fun ⟨a, ⟨G, hG⟩, ⟨H, hH⟩⟩ => by
        have hGH : G.index * H.index = p ^ k := by
          rw [hG, hH, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ a.2)]
        have hex : ∃ a' ≤ k, G.index = p ^ a' := (Nat.dvd_prime_pow hp).mp ⟨_, hGH.symm⟩
        have ha : Classical.choose hex = (a : ℕ) := by
          have h1 : p ^ (Classical.choose hex) = p ^ (a : ℕ) := by
            rw [← (Classical.choose_spec hex).2, hG]
          exact Nat.pow_right_injective hp.two_le h1
        refine Sigma.ext (Fin.ext ha) ?_
        cases a with
        | mk av hav =>
          dsimp only at ha ⊢
          subst ha
          simp }
  -- Way 2: group M by S = G ⊔ H with S.index = p^j (2*j ≤ k) and (G ⊓ H).relIndex S = p^(k - 2*j)
  let T2 := Σ (j : Fin (k / 2 + 1)) (S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ (j : ℕ)}),
    {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
      GH.1 ⊔ GH.2 = S.1 ∧ (GH.1 ⊓ GH.2).relIndex S.1 = p ^ (k - 2 * (j : ℕ))}
  have hE2 : M ≃ T2 :=
    { toFun := fun ⟨GH, hGH⟩ =>
        have hle : GH.1 ⊓ GH.2 ≤ GH.1 ⊔ GH.2 := inf_le_sup
        have hmul : (GH.1 ⊓ GH.2).relIndex (GH.1 ⊔ GH.2) * (GH.1 ⊔ GH.2).index ^ 2 = p ^ k := by
          calc
            (GH.1 ⊓ GH.2).relIndex (GH.1 ⊔ GH.2) * (GH.1 ⊔ GH.2).index ^ 2
                = ((GH.1 ⊓ GH.2).relIndex (GH.1 ⊔ GH.2) * (GH.1 ⊔ GH.2).index) *
                    (GH.1 ⊔ GH.2).index := by ring
            _ = (GH.1 ⊓ GH.2).index * (GH.1 ⊔ GH.2).index := by
                  rw [AddSubgroup.relIndex_mul_index hle]
            _ = GH.1.index * GH.2.index := index_inf_mul_index_sup GH.1 GH.2
            _ = p ^ k := hGH
        have hdvd : (GH.1 ⊔ GH.2).index ∣ p ^ k := by
          refine ⟨(GH.1 ⊓ GH.2).relIndex (GH.1 ⊔ GH.2) * (GH.1 ⊔ GH.2).index, ?_⟩
          linarith [hmul]
        have hex : ∃ j ≤ k, (GH.1 ⊔ GH.2).index = p ^ j := (Nat.dvd_prime_pow hp).mp hdvd
        let j : ℕ := Classical.choose hex
        have hj_eq : (GH.1 ⊔ GH.2).index = p ^ j := (Classical.choose_spec hex).2
        have hj2_dvd : p ^ (2 * j) ∣ p ^ k := by
          refine ⟨(GH.1 ⊓ GH.2).relIndex (GH.1 ⊔ GH.2), ?_⟩
          rw [hj_eq, ← pow_mul, mul_comm j 2] at hmul
          linarith [hmul]
        have h2j_le : 2 * j ≤ k := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hj2_dvd
        have hj_lt : j < k / 2 + 1 := by omega
        have hrel : (GH.1 ⊓ GH.2).relIndex (GH.1 ⊔ GH.2) = p ^ (k - 2 * j) := by
          rw [hj_eq, ← pow_mul, mul_comm j 2] at hmul
          have hpow : p ^ (k - 2 * j) * p ^ (2 * j) = p ^ k := by
            rw [← pow_add, Nat.sub_add_cancel h2j_le]
          exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero))
            (hmul.trans hpow.symm)
        ⟨⟨j, hj_lt⟩, ⟨GH.1 ⊔ GH.2, hj_eq⟩, ⟨GH, rfl, hrel⟩⟩
      invFun := fun ⟨j, S, ⟨GH, hsup, hrel⟩⟩ =>
        ⟨GH, by
          have hle : GH.1 ⊓ GH.2 ≤ S.1 := inf_le_sup.trans hsup.le
          have h2j_le : 2 * (j : ℕ) ≤ k := by have := j.2; omega
          calc
            GH.1.index * GH.2.index
                = (GH.1 ⊓ GH.2).index * (GH.1 ⊔ GH.2).index :=
                  (index_inf_mul_index_sup GH.1 GH.2).symm
            _ = (GH.1 ⊓ GH.2).relIndex S.1 * S.1.index * S.1.index := by
                  rw [hsup, AddSubgroup.relIndex_mul_index hle]
            _ = p ^ (k - 2 * (j : ℕ)) * p ^ (j : ℕ) * p ^ (j : ℕ) := by rw [hrel, S.2]
            _ = p ^ k := by
                  rw [mul_assoc, ← pow_add, ← two_mul, ← pow_add, Nat.sub_add_cancel h2j_le]⟩
      left_inv := fun ⟨GH, _⟩ => rfl
      right_inv := fun ⟨⟨jv, hjv⟩, ⟨S, hS⟩, ⟨GH, hsup, hrel⟩⟩ => by
        have hdvd : (GH.1 ⊔ GH.2).index ∣ p ^ k := by
          rw [hsup, hS]
          exact Nat.pow_dvd_pow p (by omega)
        have hex : ∃ j' ≤ k, (GH.1 ⊔ GH.2).index = p ^ j' := (Nat.dvd_prime_pow hp).mp hdvd
        have hj : Classical.choose hex = jv := by
          have h1 : p ^ (Classical.choose hex) = p ^ jv := by
            rw [← (Classical.choose_spec hex).2, hsup, hS]
          exact Nat.pow_right_injective hp.two_le h1
        refine Sigma.ext (Fin.ext hj) ?_
        dsimp only at hj ⊢
        subst hj
        simp only [heq_eq_eq]
        refine Sigma.ext (Subtype.ext hsup) ?_
        exact subtype_heq _ _ (by funext GH'; simp [hsup]) }
  have hcard : Nat.card T1 = Nat.card T2 := by
    rw [← Nat.card_congr hE1, Nat.card_congr hE2]
  have : ∀ a : Fin (k + 1),
      Finite ({G : AddSubgroup (Fin n → ℤ) // G.index = p ^ (a : ℕ)} ×
              {H : AddSubgroup (Fin n → ℤ) // H.index = p ^ (k - (a : ℕ))}) := fun a => by
    have := finite_subgroups_of_index (n := n) (pow_ne_zero (a : ℕ) hp.ne_zero)
    have := finite_subgroups_of_index (n := n) (pow_ne_zero (k - (a : ℕ)) hp.ne_zero)
    infer_instance
  have : ∀ j : Fin (k / 2 + 1), Finite {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ (j : ℕ)} :=
    fun j => finite_subgroups_of_index (pow_ne_zero _ hp.ne_zero)
  have : ∀ (j : Fin (k / 2 + 1)) (S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ (j : ℕ)}),
      Finite {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
        GH.1 ⊔ GH.2 = S.1 ∧ (GH.1 ⊓ GH.2).relIndex S.1 = p ^ (k - 2 * (j : ℕ))} :=
    fun j S => finite_pairs_with_sup S.1 (S.2.symm ▸ pow_ne_zero _ hp.ne_zero)
      (pow_ne_zero _ hp.ne_zero)
  have hT1 : Nat.card T1 = ∑ a ∈ Finset.range (k + 1), subCount p n a * subCount p n (k - a) := by
    rw [Nat.card_sigma,
      ← Fin.sum_univ_eq_sum_range (fun a => subCount p n a * subCount p n (k - a)) (k + 1)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Nat.card_prod]
    rfl
  have hT2 : Nat.card T2 =
      ∑ j ∈ Finset.range (k / 2 + 1), subCount p n j * coprimeCount p n (k - 2 * j) := by
    rw [Nat.card_sigma,
      ← Fin.sum_univ_eq_sum_range (fun j => subCount p n j * coprimeCount p n (k - 2 * j))
        (k / 2 + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    letI : Fintype {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ (j : ℕ)} :=
      Fintype.ofFinite _
    rw [Nat.card_sigma]
    have hfib : ∀ S : {S : AddSubgroup (Fin n → ℤ) // S.index = p ^ (j : ℕ)},
        Nat.card {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
          GH.1 ⊔ GH.2 = S.1 ∧ (GH.1 ⊓ GH.2).relIndex S.1 = p ^ (k - 2 * (j : ℕ))} =
        coprimeCount p n (k - 2 * (j : ℕ)) :=
      fun S => card_pairs_with_sup S.1 (S.2.symm ▸ pow_ne_zero _ hp.ne_zero)
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rfl
  rw [← hT1, ← hT2, hcard]

/-! ### Putting the power series identities together -/

noncomputable def C (p n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (coprimeCount p n k : ℚ)

noncomputable def G (p n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (interCount p n k : ℚ)

lemma G_eq_P_mul_C (p n : ℕ) (hp : p.Prime) : G p n = P p n * C p n := by
  ext k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [G, P, C, PowerSeries.coeff_mk]
  rw [interCount_eq_sum p n k hp]
  push_cast
  rfl

lemma P_sq_eq_sqP_mul_C (p n : ℕ) (hp : p.Prime) :
    P p n * P p n = sqPS (P p n) * C p n := by
  ext k
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  -- Left side is ∑ a ∈ range (k+1), subCount p n a * subCount p n (k - a)
  have hL : (∑ a ∈ Finset.range (k + 1),
      PowerSeries.coeff a (P p n) * PowerSeries.coeff (k - a) (P p n)) =
      ((∑ a ∈ Finset.range (k + 1), subCount p n a * subCount p n (k - a) : ℕ) : ℚ) := by
    push_cast; simp [P]
  -- Right side: filter to even indices `2 * j` for `j ∈ range (k / 2 + 1)`
  have hR : (∑ i ∈ Finset.range (k + 1),
      PowerSeries.coeff i (sqPS (P p n)) * PowerSeries.coeff (k - i) (C p n)) =
      ((∑ j ∈ Finset.range (k / 2 + 1), subCount p n j * coprimeCount p n (k - 2 * j) : ℕ) : ℚ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun i => i % 2 = 0)]
    have hodd : ∑ i ∈ (Finset.range (k + 1)).filter (fun i => ¬ i % 2 = 0),
        PowerSeries.coeff i (sqPS (P p n)) * PowerSeries.coeff (k - i) (C p n) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_filter] at hi
      simp [coeff_sqPS, hi.2]
    rw [hodd, add_zero]
    push_cast
    symm
    refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h; omega
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨i / 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      simp [coeff_sqPS, P, C]
  rw [hL, hR, prod_index_count_eq p n k hp]

lemma main_proof : type_of% @OMA.S_mo_501665.main := by
  intro p hp n k _ _
  have hP : P p n = PowerSeries.invOfUnit (↑(F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero) :=
    P_eq_invOfUnit_F p n hp
  have hsq : sqPS (↑(F p n) : PowerSeries ℚ) * sqPS (P p n) = 1 := by
    rw [← sqPS_mul, F_mul_P p n hp, sqPS_one]
  have hC : C p n = sqPS (↑(F p n) : PowerSeries ℚ) * (P p n * P p n) := by
    calc
      C p n = 1 * C p n := (one_mul _).symm
      _ = (sqPS (↑(F p n) : PowerSeries ℚ) * sqPS (P p n)) * C p n := by rw [hsq]
      _ = sqPS (↑(F p n) : PowerSeries ℚ) * (sqPS (P p n) * C p n) := by rw [mul_assoc]
      _ = sqPS (↑(F p n) : PowerSeries ℚ) * (P p n * P p n) := by
            rw [← P_sq_eq_sqP_mul_C p n hp]
  have hG : G p n = (↑((F p n).comp (Polynomial.X ^ 2)) : PowerSeries ℚ) *
      (PowerSeries.invOfUnit (↑(F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero)) ^ 3 := by
    rw [G_eq_P_mul_C p n hp, hC, sqPS_coe_poly, ← hP]
    ring
  have hcoeff := congrArg (PowerSeries.coeff (R := ℚ) k) hG
  rw [← hcoeff]
  simp only [G, PowerSeries.coeff_mk, interCount]
  congr 1
  simp only [AddSubgroup.relIndex_top_right]

end OMA.S_mo_501665.Proof

theorem OMA.solution : type_of% @OMA.S_mo_501665.main :=
  OMA.S_mo_501665.Proof.main_proof
