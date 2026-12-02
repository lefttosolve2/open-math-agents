import OMAStatements.S_mo_415983

open Set Finset

private noncomputable def resMap {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (S : Finset (Fin n)) :
    V →ₗ[ℝ] (S → ℝ) where
  toFun v i := v.1 i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def evDual {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (i : Fin n) :
    Module.Dual ℝ V :=
  (LinearMap.proj i).comp V.subtype

private lemma span_evDual_eq_top_of_resMap_injective {n : ℕ}
    (V : Submodule ℝ (Fin n → ℝ)) (I : Finset (Fin n))
    (hinj : Function.Injective (resMap V I)) :
    Submodule.span ℝ (evDual V '' (I : Set (Fin n))) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  obtain ⟨R, hRL⟩ := (resMap V I).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hf_eq : f = ∑ i : I, (f (R (Pi.single i 1))) • evDual V i.1 := by
    ext v
    have hv : R (resMap V I v) = v := LinearMap.congr_fun hRL v
    have hdecomp : resMap V I v = ∑ i : I, (resMap V I v i) • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← hv, hdecomp, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply, evDual,
      LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.proj_apply, resMap,
      LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hf_eq]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨i.1, i.2, rfl⟩

private lemma resMap_injective_of_span_evDual_eq_top {n : ℕ}
    (V : Submodule ℝ (Fin n → ℝ)) (S : Finset (Fin n))
    (hspan : Submodule.span ℝ (evDual V '' (S : Set (Fin n))) = ⊤) :
    Function.Injective (resMap V S) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hv_zero : ∀ f : Module.Dual ℝ V, f v = 0 := by
    let K : Submodule ℝ (Module.Dual ℝ V) := LinearMap.ker (Module.Dual.eval ℝ V v)
    have hle : Submodule.span ℝ (evDual V '' (S : Set (Fin n))) ≤ K := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      show evDual V i v = 0
      have h1 := congrFun hv ⟨i, hi⟩
      exact h1
    rw [hspan] at hle
    intro f
    exact hle (Submodule.mem_top : f ∈ ⊤)
  apply Subtype.ext
  ext i
  exact hv_zero (evDual V i)

private lemma exists_subset_card_resMap_injective {n m : ℕ}
    (V : Submodule ℝ (Fin n → ℝ)) (hm : Module.finrank ℝ V = m)
    (I : Finset (Fin n)) (hinj : Function.Injective (resMap V I)) :
    ∃ S : Finset (Fin n), S ⊆ I ∧ S.card = m ∧ Function.Injective (resMap V S) := by
  have hspan : Submodule.span ℝ (evDual V '' (I : Set (Fin n))) = ⊤ :=
    span_evDual_eq_top_of_resMap_injective V I hinj
  obtain ⟨B, hBsub, hBspan, hBind⟩ := exists_linearIndependent ℝ (evDual V '' (I : Set (Fin n)))
  rw [hspan] at hBspan
  let b : Module.Basis B ℝ (Module.Dual ℝ V) := Module.Basis.mk hBind (by rw [Subtype.range_coe, hBspan])
  have hBfin : B.Finite :=
    ((evDual V '' (I : Set (Fin n))).toFinite).subset hBsub
  haveI : Fintype B := hBfin.fintype
  have hBcard : Fintype.card B = m := by
    rw [← Module.finrank_eq_card_basis b, Subspace.dual_finrank_eq, hm]
  -- Pick a preimage in I for each element of B
  have hpre : ∀ y : B, ∃ i ∈ I, evDual V i = y.1 := fun y => hBsub y.2
  let pick : B → Fin n := fun y => (hpre y).choose
  have hpick_mem : ∀ y : B, pick y ∈ I := fun y => (hpre y).choose_spec.1
  have hpick_eq : ∀ y : B, evDual V (pick y) = y.1 := fun y => (hpre y).choose_spec.2
  have hpick_inj : Function.Injective pick := by
    intro y₁ y₂ h
    apply Subtype.ext
    rw [← hpick_eq y₁, ← hpick_eq y₂, h]
  let S : Finset (Fin n) := Finset.univ.image pick
  refine ⟨S, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨y, _, rfl⟩
    exact hpick_mem y
  · rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, hBcard]
  · apply resMap_injective_of_span_evDual_eq_top
    have hBeq : evDual V '' (S : Set (Fin n)) = B := by
      ext f
      simp only [Set.mem_image, Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        rw [hpick_eq]
        exact y.2
      · intro hf
        exact ⟨pick ⟨f, hf⟩, ⟨⟨f, hf⟩, rfl⟩, hpick_eq ⟨f, hf⟩⟩
    rw [hBeq, hBspan]

private lemma resMap_injective_of_extremePoint {n : ℕ}
    (V : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ)
    (hx : x ∈ Set.extremePoints ℝ (Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)))) :
    Function.Injective (resMap V (Finset.univ.filter fun i : Fin n => x i = 0 ∨ x i = 1)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  by_contra hv0
  have hx_mem : x ∈ Set.Icc (0 : Fin n → ℝ) 1 ∧ x ∈ V := hx.1
  have hev_all : ∀ᶠ t in nhds (0 : ℝ), ∀ i : Fin n, 0 ≤ x i + t * v.1 i ∧ x i + t * v.1 i ≤ 1 := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : x i = 0 ∨ x i = 1
    · have hvi : v.1 i = 0 := by
        have h1 := congrFun hv ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        exact h1
      filter_upwards with t
      rw [hvi, mul_zero, add_zero]
      exact ⟨hx_mem.1.1 i, hx_mem.1.2 i⟩
    · push_neg at hi
      have hpos : 0 < x i := lt_of_le_of_ne (hx_mem.1.1 i) (Ne.symm hi.1)
      have hlt1 : x i < 1 := lt_of_le_of_ne (hx_mem.1.2 i) hi.2
      have hcont : Continuous (fun t : ℝ => x i + t * v.1 i) := by fun_prop
      have h0 : x i + (0 : ℝ) * v.1 i ∈ Set.Ioo (0 : ℝ) 1 := by simp [hpos, hlt1]
      have hev_ioo : ∀ᶠ t in nhds (0 : ℝ), x i + t * v.1 i ∈ Set.Ioo (0 : ℝ) 1 :=
        hcont.continuousAt.eventually (isOpen_Ioo.mem_nhds h0)
      filter_upwards [hev_ioo] with t ht
      exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨δ, hδpos, hδ⟩ := hev_all
  let t : ℝ := δ / 2
  have htpos : 0 < t := half_pos hδpos
  have ht_dist : dist t 0 < δ := by
    dsimp only [t]; rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]; linarith
  have hmt_dist : dist (-t) 0 < δ := by
    dsimp only [t]; rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδpos)]; linarith
  let y₁ : Fin n → ℝ := x + t • v.1
  let y₂ : Fin n → ℝ := x + (-t) • v.1
  have hy₁ : y₁ ∈ Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)) := by
    refine ⟨⟨fun i => (hδ ht_dist i).1, fun i => (hδ ht_dist i).2⟩, ?_⟩
    exact V.add_mem hx_mem.2 (V.smul_mem t v.2)
  have hy₂ : y₂ ∈ Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)) := by
    refine ⟨⟨fun i => (hδ hmt_dist i).1, fun i => (hδ hmt_dist i).2⟩, ?_⟩
    exact V.add_mem hx_mem.2 (V.smul_mem (-t) v.2)
  have hx_seg : x ∈ openSegment ℝ y₁ y₂ := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    simp only [y₁, y₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hxy₁ : y₁ = x := hx.2 hy₁ hy₂ hx_seg
  have htv : t • v.1 = 0 := by
    have h1 : x + t • v.1 = x := hxy₁
    exact add_left_cancel (h1.trans (add_zero x).symm)
  have hv1 : v.1 = 0 := (smul_eq_zero.mp htv).resolve_left (ne_of_gt htpos)
  exact hv0 (Subtype.ext hv1)

theorem OMA.solution : type_of% @OMA.S_mo_415983.main := by
  intro n m V hm h1V
  let K : Set (Fin n → ℝ) := Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ))
  let E : Set (Fin n → ℝ) := Set.extremePoints ℝ K
  change E.encard ≤ ((2 + n.choose m * (2 ^ m - 2) : ℕ) : ℕ∞)
  by_cases hm0 : m = 0
  · have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp (hm.trans hm0)
    have hEsub : E ⊆ {(0 : Fin n → ℝ)} := by
      intro x hx
      have hxV : x ∈ V := hx.1.2
      rw [hVbot, Submodule.mem_bot] at hxV
      exact Set.mem_singleton_iff.mpr hxV
    calc E.encard ≤ ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)).encard := Set.encard_le_encard hEsub
      _ = 1 := Set.encard_singleton _
      _ ≤ ((2 + n.choose m * (2 ^ m - 2) : ℕ) : ℕ∞) := by
        exact_mod_cast (by omega : 1 ≤ 2 + n.choose m * (2 ^ m - 2))
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    let E' : Set (Fin n → ℝ) := E \ {(0 : Fin n → ℝ), (1 : Fin n → ℝ)}
    have hE_union : E ⊆ ({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ)) ∪ E' := by
      intro x hx
      by_cases h01 : x ∈ ({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ))
      · exact Or.inl h01
      · exact Or.inr ⟨hx, h01⟩
    let GoodS := {S : Finset (Fin n) // S.card = m ∧ Function.Injective (resMap V S)}
    let NonConst (S : Finset (Fin n)) :=
      {b : S → Bool // b ≠ (fun _ => false) ∧ b ≠ (fun _ => true)}
    let Targets := Σ S : GoodS, NonConst S.1
    -- For every x ∈ E', construct a target in Targets
    have hex_target : ∀ x : E', ∃ t : Targets,
        ∀ i : t.1.1, x.1 i.1 = if t.2.1 i then 1 else 0 := by
      rintro ⟨x, hxE, hx01⟩
      have hx0 : x ≠ 0 := fun h => hx01 (Or.inl h)
      have hx1 : x ≠ 1 := fun h => hx01 (Or.inr h)
      let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n => x i = 0 ∨ x i = 1
      have hI_inj : Function.Injective (resMap V I) := resMap_injective_of_extremePoint V x hxE
      obtain ⟨S, hSI, hScard, hSinj⟩ := exists_subset_card_resMap_injective V hm I hI_inj
      let b : S → Bool := fun i => decide (x i.1 = 1)
      have hb_val : ∀ i : S, x i.1 = if b i then 1 else 0 := by
        intro i
        have hiI : x i.1 = 0 ∨ x i.1 = 1 := (Finset.mem_filter.mp (hSI i.2)).2
        rcases hiI with h0 | h1
        · simp [b, h0]
        · simp [b, h1]
      have hb0 : b ≠ (fun _ => false) := by
        intro hbf
        have hres0 : resMap V S ⟨x, hxE.1.2⟩ = resMap V S 0 := by
          ext i
          have hbi : b i = false := congrFun hbf i
          simp [resMap, hb_val i, hbi]
        have hxeq : (⟨x, hxE.1.2⟩ : V) = 0 := hSinj hres0
        exact hx0 (congrArg Subtype.val hxeq)
      have hb1 : b ≠ (fun _ => true) := by
        intro hbt
        have hres1 : resMap V S ⟨x, hxE.1.2⟩ = resMap V S ⟨1, h1V⟩ := by
          ext i
          have hbi : b i = true := congrFun hbt i
          simp [resMap, hb_val i, hbi]
        have hxeq : (⟨x, hxE.1.2⟩ : V) = ⟨1, h1V⟩ := hSinj hres1
        exact hx1 (congrArg Subtype.val hxeq)
      exact ⟨⟨⟨S, hScard, hSinj⟩, ⟨b, hb0, hb1⟩⟩, hb_val⟩
    let φ : E' → Targets := fun x => (hex_target x).choose
    have hφ_spec : ∀ x : E', ∀ i : (φ x).1.1, x.1 i.1 = if (φ x).2.1 i then 1 else 0 :=
      fun x => (hex_target x).choose_spec
    have hφ_inj : Function.Injective φ := by
      intro x₁ x₂ h
      let S := (φ x₁).1.1
      have hSinj : Function.Injective (resMap V S) := (φ x₁).1.2.2
      have hres_eq : resMap V S ⟨x₁.1, x₁.2.1.1.2⟩ = resMap V S ⟨x₂.1, x₂.2.1.1.2⟩ := by
        ext i
        change x₁.1 i.1 = x₂.1 i.1
        rw [hφ_spec x₁ i]
        have h2 := hφ_spec x₂
        have hcast : ∀ (t₁ t₂ : Targets) (heq : t₁ = t₂)
            (hspec : ∀ j : t₂.1.1, x₂.1 j.1 = if t₂.2.1 j then 1 else 0)
            (j : t₁.1.1), x₂.1 j.1 = if t₁.2.1 j then 1 else 0 := by
          rintro t _ rfl hspec j; exact hspec j
        exact (hcast (φ x₁) (φ x₂) h h2 i).symm
      apply Subtype.ext
      exact congrArg (fun v : V => (v : Fin n → ℝ)) (hSinj hres_eq)
    classical
    have hE'_card : E'.encard ≤ (Fintype.card Targets : ℕ∞) := by
      haveI : Finite E' := Finite.of_injective φ hφ_inj
      haveI : Fintype E' := Fintype.ofFinite E'
      have hle : Nat.card E' ≤ Nat.card Targets := Nat.card_le_card_of_injective φ hφ_inj
      rw [Set.encard_eq_coe_toFinset_card]
      have h1 : E'.toFinset.card = Nat.card E' := by
        rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
        exact Fintype.card_congr (Equiv.setCongr (Set.coe_toFinset E'))
      rw [h1, ← Nat.card_eq_fintype_card]
      exact_mod_cast hle
    have hGoodS_card : Fintype.card GoodS ≤ n.choose m := by
      let f : GoodS → (Finset.univ : Finset (Fin n)).powersetCard m :=
        fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2.1⟩⟩
      have hf_inj : Function.Injective f := fun S₁ S₂ h => by
        apply Subtype.ext
        exact congrArg (fun x : (Finset.univ : Finset (Fin n)).powersetCard m => x.1) h
      calc Fintype.card GoodS
          ≤ Fintype.card ((Finset.univ : Finset (Fin n)).powersetCard m) :=
            Fintype.card_le_of_injective f hf_inj
        _ = ((Finset.univ : Finset (Fin n)).powersetCard m).card := Fintype.card_coe _
        _ = n.choose m := by simp
    have hNonConst_card : ∀ S : GoodS, Fintype.card (NonConst S.1) = 2 ^ m - 2 := by
      intro S
      have hSne : S.1.Nonempty := Finset.card_pos.mp (S.2.1.symm ▸ hm_pos)
      have hne_ft : (fun _ : S.1 => false) ≠ (fun _ : S.1 => true) := by
        obtain ⟨i, hi⟩ := hSne
        intro h
        have := congrFun h ⟨i, hi⟩
        exact Bool.false_ne_true this
      let allB : Finset (S.1 → Bool) := Finset.univ
      let rem : Finset (S.1 → Bool) := {fun _ => false, fun _ => true}
      have hrem_card : rem.card = 2 := Finset.card_pair hne_ft
      have hfilt : (allB \ rem).card = Fintype.card (NonConst S.1) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ?_
        refine
          { toFun := fun b => ⟨b.1, by
              have hb := Finset.mem_sdiff.mp b.2
              simp only [rem, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
              exact hb.2⟩
            invFun := fun b => ⟨b.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
              simp only [rem, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact b.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [← hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, S.2.1, hrem_card]
    have hTargets_card : Fintype.card Targets ≤ n.choose m * (2 ^ m - 2) := by
      rw [Fintype.card_sigma]
      simp_rw [hNonConst_card]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hGoodS_card
    have hpair_card : ({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ)).encard ≤ 2 := by
      calc ({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ)).encard
          ≤ ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)).encard +
              ({(1 : Fin n → ℝ)} : Set (Fin n → ℝ)).encard := Set.encard_union_le _ _
        _ = 1 + 1 := by simp
        _ = 2 := by norm_num
    calc E.encard
        ≤ (({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ)) ∪ E').encard :=
          Set.encard_le_encard hE_union
      _ ≤ ({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ)).encard + E'.encard :=
          Set.encard_union_le _ _
      _ ≤ 2 + (Fintype.card Targets : ℕ∞) := add_le_add hpair_card hE'_card
      _ ≤ 2 + ((n.choose m * (2 ^ m - 2) : ℕ) : ℕ∞) := by
          gcongr
      _ = ((2 + n.choose m * (2 ^ m - 2) : ℕ) : ℕ∞) := by norm_cast
