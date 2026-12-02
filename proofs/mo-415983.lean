import OMAStatements.S_mo_415983
import Mathlib

namespace OMA.W205c

lemma ext_inj {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ)
    (hx : x ∈ Set.extremePoints ℝ (Set.Icc 0 1 ∩ (V : Set (Fin n → ℝ)))) :
    ∀ v ∈ V, (∀ i, (x i = 0 ∨ x i = 1) → v i = 0) → v = 0 := by
  intro v hv hfix
  rw [mem_extremePoints] at hx
  obtain ⟨⟨⟨h0, h1⟩, hxV⟩, hext⟩ := hx
  have hev : ∀ᶠ t in nhds (0:ℝ), ∀ i, (0 ≤ x i + t * v i ∧ x i + t * v i ≤ 1) ∧
      (0 ≤ x i - t * v i ∧ x i - t * v i ≤ 1) := by
    rw [Filter.eventually_all]
    intro i
    have h0i : 0 ≤ x i := h0 i
    have h1i : x i ≤ 1 := h1 i
    by_cases hi : x i = 0 ∨ x i = 1
    · have hvi := hfix i hi
      refine Filter.Eventually.of_forall (fun t => ?_)
      rw [hvi]; simp only [mul_zero, add_zero, sub_zero]
      exact ⟨⟨h0i, h1i⟩, ⟨h0i, h1i⟩⟩
    · push_neg at hi
      have hpos : 0 < x i := lt_of_le_of_ne h0i (Ne.symm hi.1)
      have hlt : x i < 1 := lt_of_le_of_ne h1i hi.2
      have c1 : Filter.Tendsto (fun t : ℝ => x i + t * v i) (nhds 0) (nhds (x i)) := by
        have : Continuous (fun t : ℝ => x i + t * v i) := by fun_prop
        simpa using this.tendsto 0
      have c2 : Filter.Tendsto (fun t : ℝ => x i - t * v i) (nhds 0) (nhds (x i)) := by
        have : Continuous (fun t : ℝ => x i - t * v i) := by fun_prop
        simpa using this.tendsto 0
      have e1 := c1.eventually (Ioo_mem_nhds hpos hlt)
      have e2 := c2.eventually (Ioo_mem_nhds hpos hlt)
      filter_upwards [e1, e2] with t ht1 ht2
      exact ⟨⟨ht1.1.le, ht1.2.le⟩, ⟨ht2.1.le, ht2.2.le⟩⟩
  have hev' := (hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))
  obtain ⟨t, ht, htpos⟩ := hev'.exists
  have m1 : x + t • v ∈ Set.Icc 0 1 ∩ (V : Set (Fin n → ℝ)) :=
    ⟨⟨fun i => by simpa using (ht i).1.1, fun i => by simpa using (ht i).1.2⟩,
      V.add_mem hxV (V.smul_mem t hv)⟩
  have m2 : x - t • v ∈ Set.Icc 0 1 ∩ (V : Set (Fin n → ℝ)) :=
    ⟨⟨fun i => by simpa using (ht i).2.1, fun i => by simpa using (ht i).2.2⟩,
      V.sub_mem hxV (V.smul_mem t hv)⟩
  have hseg : x ∈ openSegment ℝ (x + t • v) (x - t • v) :=
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by ext i; simp; ring⟩
  have h := (hext _ m1 _ m2 hseg).1
  have htv : t • v = 0 := by
    calc t • v = (x + t • v) - x := by abel
      _ = 0 := by rw [h]; simp
  exact (smul_eq_zero.mp htv).resolve_left htpos.ne'

lemma choose_T {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (p : Fin n → Prop)
    (hinj : ∀ v ∈ V, (∀ i, p i → v i = 0) → v = 0) :
    ∃ T : Finset (Fin n), T.card = Module.finrank ℝ V ∧ (∀ i ∈ T, p i) ∧
      ∀ v ∈ V, (∀ i ∈ T, v i = 0) → v = 0 := by
  classical
  let φ : {i // p i} → Module.Dual ℝ V := fun i =>
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (i : Fin n)).comp V.subtype
  have hφ : ∀ i (w : V), φ i w = (w : Fin n → ℝ) i := fun i w => rfl
  have hspan : Submodule.span ℝ (Set.range φ) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    apply hf
    set w := (Module.evalEquiv ℝ V).symm f
    have hfw : ∀ g, f g = g w := fun g => by simp [w]
    have hw0 : (w : Fin n → ℝ) = 0 := hinj w w.2 (fun i hi => by
      have := hle (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      rw [LinearMap.mem_ker, hfw, hφ] at this; exact this)
    have hw : w = 0 := (Submodule.coe_eq_zero).mp hw0
    ext g; rw [hfw, hw, map_zero]; rfl
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ φ
  rw [hspan] at hsp
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let b := Module.Basis.mk hli (by rw [hsp])
  have hcard : Fintype.card κ = Module.finrank ℝ V := by
    rw [← Subspace.dual_finrank_eq, Module.finrank_eq_card_basis b]
  refine ⟨Finset.univ.image (fun k => (a k : Fin n)), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (show Function.Injective (fun k => (a k : Fin n)) from Subtype.val_injective.comp ha), Finset.card_univ,
      hcard]
  · intro i hi
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
    obtain ⟨k, rfl⟩ := hi
    exact (a k).2
  · intro v hv hT
    have hall : ∀ g : Module.Dual ℝ V, g ⟨v, hv⟩ = 0 := by
      intro g
      have hg : g ∈ Submodule.span ℝ (Set.range (φ ∘ a)) := by rw [hsp]; trivial
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨k, rfl⟩ := hg
        show v (a k : Fin n) = 0
        exact hT _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      | zero => simp
      | add g1 g2 _ _ h1 h2 => simp [h1, h2]
      | smul c g _ h => simp [h]
    have := (Module.forall_dual_apply_eq_zero_iff ℝ (⟨v, hv⟩ : V)).mp hall
    simpa using congrArg Subtype.val this

end OMA.W205c

open OMA.W205c in
theorem OMA.solution : type_of% @OMA.S_mo_415983.main := by
  intro n m V hm h1V
  classical
  set P := Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)) with hP
  set E := Set.extremePoints ℝ P with hE
  have hT : ∀ x ∈ E, ∃ T : Finset (Fin n), T.card = m ∧ (∀ i ∈ T, x i = 0 ∨ x i = 1) ∧
      ∀ v ∈ V, (∀ i ∈ T, v i = 0) → v = 0 := fun x hx => hm ▸ choose_T V _ (ext_inj V x hx)
  choose! Tf hTcard hTfix hTinj using hT
  let g : (Fin n → ℝ) → Finset (Fin n) × Finset (Fin n) :=
    fun x => (Tf x, (Tf x).filter (fun i => x i = 1))
  let tgt : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (Finset.univ.powersetCard m).biUnion
      (fun T => (T.powerset.filter (fun A => A ≠ ∅ ∧ A ≠ T)).image (fun A => (T, A)))
  have key : ∀ x ∈ E, ∀ y ∈ V, (∀ i ∈ Tf x, x i = y i) → x = y := by
    intro x hx y hy h
    have hxV : x ∈ V := hx.1.2
    have := hTinj x hx (x - y) (V.sub_mem hxV hy) (fun i hi => by simp [h i hi])
    exact sub_eq_zero.mp this
  have hmaps : Set.MapsTo g (E \ {0, 1}) (tgt : Set _) := by
    rintro x ⟨hxE, hx01⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx01
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨Tf x, by simp [Finset.mem_powersetCard, hTcard x hxE], ?_⟩
    rw [Finset.mem_image]
    refine ⟨_, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
    · intro hempty
      apply hx01.1
      apply key x hxE 0 V.zero_mem
      intro i hi
      rcases hTfix x hxE i hi with h | h
      · simp [h]
      · exfalso
        have : i ∈ (Tf x).filter (fun i => x i = 1) := Finset.mem_filter.2 ⟨hi, h⟩
        rw [hempty] at this; simp at this
    · intro hfull
      apply hx01.2
      apply key x hxE 1 h1V
      intro i hi
      have : i ∈ (Tf x).filter (fun i => x i = 1) := by rw [hfull]; exact hi
      simpa using (Finset.mem_filter.1 this).2
  have hinj : Set.InjOn g (E \ {0, 1}) := by
    rintro x ⟨hxE, -⟩ y ⟨hyE, -⟩ hxy
    simp only [g, Prod.mk.injEq] at hxy
    obtain ⟨hT, hA⟩ := hxy
    apply key x hxE y (hyE.1.2)
    intro i hi
    have hi' : i ∈ Tf y := hT ▸ hi
    have hiff : x i = 1 ↔ y i = 1 := by
      constructor
      · intro h
        have : i ∈ (Tf x).filter (fun i => x i = 1) := Finset.mem_filter.2 ⟨hi, h⟩
        rw [hA] at this; exact (Finset.mem_filter.1 this).2
      · intro h
        have : i ∈ (Tf y).filter (fun i => y i = 1) := Finset.mem_filter.2 ⟨hi', h⟩
        rw [← hA] at this; exact (Finset.mem_filter.1 this).2
    rcases hTfix x hxE i hi with h | h <;> rcases hTfix y hyE i hi' with h' | h'
    · rw [h, h']
    · exfalso; rw [h] at hiff; norm_num at hiff; exact hiff h'
    · exfalso; rw [h'] at hiff; norm_num at hiff; exact hiff h
    · rw [h, h']
  have hcardtgt : tgt.card ≤ n.choose m * (2 ^ m - 2) := by
    calc tgt.card ≤ ∑ T ∈ Finset.univ.powersetCard m,
          ((T.powerset.filter (fun A => A ≠ ∅ ∧ A ≠ T)).image (fun A => (T, A))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard m, (2 ^ m - 2) := by
          apply Finset.sum_le_sum
          intro T hT
          rw [Finset.mem_powersetCard] at hT
          refine (Finset.card_image_le).trans ?_
          have hsub : T.powerset.filter (fun A => A ≠ ∅ ∧ A ≠ T) ⊆
              (T.powerset.erase ∅).erase T := by
            intro A hA
            rw [Finset.mem_filter] at hA
            rw [Finset.mem_erase, Finset.mem_erase]
            exact ⟨hA.2.2, hA.2.1, hA.1⟩
          refine (Finset.card_le_card hsub).trans ?_
          have hc1 : (T.powerset.erase ∅).card = 2 ^ m - 1 := by
            rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset T), Finset.card_powerset,
              hT.2]
          rw [Finset.card_erase_eq_ite]
          split_ifs with hmem
          · rw [hc1]; omega
          · have hTe : T = ∅ := by
              by_contra hne
              exact hmem (Finset.mem_erase.2 ⟨hne, Finset.mem_powerset_self T⟩)
            rw [hc1]
            have : m = 0 := by rw [← hT.2, hTe, Finset.card_empty]
            subst this; simp
      _ = n.choose m * (2 ^ m - 2) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have hsplit : E ⊆ ({0, 1} : Set (Fin n → ℝ)) ∪ (E \ {0, 1}) := by
    intro x hx
    by_cases h : x ∈ ({0, 1} : Set (Fin n → ℝ))
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have h01 : ({0, 1} : Set (Fin n → ℝ)).encard ≤ 2 := by
    refine (Set.encard_insert_le _ _).trans ?_
    rw [Set.encard_singleton]; norm_num
  have hrest : (E \ {0, 1}).encard ≤ (tgt.card : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_le_encard_of_injOn hmaps hinj
  calc E.encard ≤ ({0, 1} : Set (Fin n → ℝ)).encard + (E \ {0, 1}).encard :=
        (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ 2 + (tgt.card : ℕ∞) := add_le_add h01 hrest
    _ ≤ ((2 + n.choose m * (2 ^ m - 2) : ℕ) : ℕ∞) := by
        rw [Nat.cast_add]
        exact add_le_add (le_of_eq (by norm_num)) (by exact_mod_cast hcardtgt)
