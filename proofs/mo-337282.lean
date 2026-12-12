import OMAStatements.S_mo_337282

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace OMA.P_mo_337282
universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

theorem nsmul_id_comp_ext (k : ℕ) {G A : C} (x : Ext.{w} G A 1) :
    (Ext.mk₀ (k • 𝟙 G)).comp x (zero_add 1) = k • x := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Ext.mk₀_add, Ext.add_comp, ih, Ext.mk₀_id_comp, succ_nsmul]

theorem ext_comp_nsmul_id (k : ℕ) {G A : C} (x : Ext.{w} G A 1) :
    x.comp (Ext.mk₀ (k • 𝟙 A)) (add_zero 1) = k • x := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Ext.mk₀_add, Ext.comp_add, ih, Ext.comp_mk₀_id, succ_nsmul]

omit [HasExt.{w} C] in
theorem hom_zero {K G A : C} (k : ℕ) (hA : k • 𝟙 A = 0) (i : K ⟶ G)
    (hz : i ≫ (k • 𝟙 G) = 0) (hs : (ShortComplex.mk i (k • 𝟙 G) hz).ShortExact)
    (f : G ⟶ A) : (k • 𝟙 G) ≫ f = 0 ∧ f = 0 := by
  have h1 : (k • 𝟙 G) ≫ f = 0 := by
    have : (k • 𝟙 G) ≫ f = f ≫ (k • 𝟙 A) := by simp
    rw [this, hA, comp_zero]
  refine ⟨h1, ?_⟩
  have : Epi (k • 𝟙 G) := hs.epi_g
  rw [← cancel_epi (k • 𝟙 G), h1, comp_zero]

theorem ext_zero {G A : C} (k : ℕ) (hA : k • 𝟙 A = 0) (x : Ext.{w} G A 1) :
    (Ext.mk₀ (k • 𝟙 G)).comp x (zero_add 1) = 0 := by
  rw [nsmul_id_comp_ext, ← ext_comp_nsmul_id, hA, Ext.mk₀_zero, Ext.comp_zero]

theorem delta_bij {K G A : C} (k : ℕ) (hA : k • 𝟙 A = 0) (i : K ⟶ G)
    (hz : i ≫ (k • 𝟙 G) = 0) (hs : (ShortComplex.mk i (k • 𝟙 G) hz).ShortExact) :
    Function.Bijective (fun f : K ⟶ A => hs.extClass.comp (Ext.mk₀ f) (add_zero 1)) := by
  constructor
  · refine (injective_iff_map_eq_zero' (AddMonoidHom.mk' (fun f : K ⟶ A =>
      hs.extClass.comp (Ext.mk₀ f) (add_zero 1)) (by
        intro a b
        rw [Ext.mk₀_add, Ext.comp_add]))).2 ?_
    intro f
    change hs.extClass.comp (Ext.mk₀ f) (add_zero 1) = 0 ↔ f = 0
    constructor
    · intro hf
      obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hs A (Ext.mk₀ f) (add_zero 1) hf
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective G A).2 x₂
      have hg : g = 0 := (hom_zero k hA i hz hs g).2
      rw [hg, Ext.mk₀_zero, Ext.comp_zero] at hx₂
      apply (Ext.mk₀_bijective K A).1
      rw [← hx₂, Ext.mk₀_zero]
    · rintro rfl
      simp
  · intro x
    obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hs A x (ext_zero k hA x) (add_zero 1)
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective K A).2 x₁
    exact ⟨f, hx₁⟩

omit [HasExt.{w} C] in
theorem ext_shortExact {K G A : C} (π : G ⟶ G) (i : K ⟶ G)
    (hz : i ≫ π = 0) (hs : (ShortComplex.mk i π hz).ShortExact) (f : K ⟶ A) :
    (OMA.S_mo_337282.extension (ShortComplex.mk i π hz) f).ShortExact := by
  have : Mono i := hs.mono_f
  have : Epi π := hs.epi_g
  have hz' : i ≫ π = f ≫ 0 := by simp [hz]
  have hepi : Epi (pushout.desc (f := i) (g := f) π 0 hz') :=
    epi_of_epi_fac (pushout.inl_desc _ _ _)
  have hw : ∀ {Z : C} (h : pushout i f ⟶ Z), pushout.inr i f ≫ h = 0 →
      i ≫ pushout.inl i f ≫ h = 0 := by
    intro Z h hh
    rw [← Category.assoc, pushout.condition, Category.assoc, hh, comp_zero]
  let d : ∀ {Z : C} (h : pushout i f ⟶ Z), pushout.inr i f ≫ h = 0 → (G ⟶ Z) :=
    fun h hh => hs.gIsCokernel.desc (CokernelCofork.ofπ (pushout.inl i f ≫ h) (hw h hh))
  have hd : ∀ {Z : C} (h : pushout i f ⟶ Z) (hh : pushout.inr i f ≫ h = 0),
      π ≫ d h hh = pushout.inl i f ≫ h := fun h hh =>
    hs.gIsCokernel.fac (CokernelCofork.ofπ (pushout.inl i f ≫ h) (hw h hh))
      WalkingParallelPair.one
  have hex := (ShortComplex.exact_and_epi_g_iff_g_is_cokernel
    (OMA.S_mo_337282.extension (ShortComplex.mk i π hz) f)).2 ⟨by
      refine CokernelCofork.IsColimit.ofπ _ _ (fun {Z} h hh => d h hh) ?_ ?_
      · intro Z h hh
        apply pushout.hom_ext
        · exact (pushout.inl_desc_assoc _ _ _ _).trans (hd h hh)
        · refine (pushout.inr_desc_assoc _ _ _ _).trans ?_
          rw [zero_comp]
          exact Eq.symm hh
      · intro Z h hh m hm
        rw [← cancel_epi (pushout.desc (f := i) (g := f) π 0 hz')]
        apply pushout.hom_ext
        · refine (pushout.inl_desc_assoc _ _ _ _).trans ?_
          refine Eq.trans ?_ (pushout.inl_desc_assoc _ _ _ _).symm
          rw [hd h hh]
          rw [← hm]
          exact (pushout.inl_desc_assoc _ _ _ _).symm
        · refine (pushout.inr_desc_assoc _ _ _ _).trans ?_
          refine Eq.trans ?_ (pushout.inr_desc_assoc _ _ _ _).symm
          rw [zero_comp, zero_comp]⟩
  exact { exact := hex.1, mono_f := by
            change Mono (pushout.inr i f)
            infer_instance
          epi_g := hex.2 }

theorem ext_class {K G A : C} (π : G ⟶ G) (i : K ⟶ G)
    (hz : i ≫ π = 0) (hs : (ShortComplex.mk i π hz).ShortExact) (f : K ⟶ A)
    (ht : (OMA.S_mo_337282.extension (ShortComplex.mk i π hz) f).ShortExact) :
    ht.extClass = hs.extClass.comp (Ext.mk₀ f) (add_zero 1) := by
  have := ShortComplex.ShortExact.extClass_naturality hs ht
    { τ₁ := f, τ₂ := pushout.inl i f, τ₃ := 𝟙 G
      comm₁₂ := pushout.condition.symm
      comm₂₃ := (pushout.inl_desc _ _ _).trans (Category.comp_id _).symm }
  rw [this]
  exact (Ext.mk₀_id_comp _).symm

end OMA.P_mo_337282

/-- Since p^n kills A and p^n on G is epi, Hom(G,A)=0 and p^n kills Ext^1(G,A), so the contravariant long exact sequence makes the boundary bijective; the pushout extension is short exact by the universal property and its class is the boundary by naturality of extClass. -/
theorem OMA.solution : type_of% @OMA.S_mo_337282.main := by
  intro C _ _ _ R _ p n hpn K G A φ i hz hs
  have hA : (p ^ n) • 𝟙 A = 0 := by
    have h1 : φ ((p : R) ^ n) = 0 := by rw [hpn, map_zero]
    rw [map_pow, map_natCast] at h1
    have h2 : (p ^ n) • (1 : End A) = 0 := by
      rw [nsmul_eq_mul, mul_one, Nat.cast_pow]
      exact h1
    exact h2
  refine ⟨OMA.P_mo_337282.hom_zero _ hA i hz hs, OMA.P_mo_337282.ext_zero _ hA, ?_⟩
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' (fun f : K ⟶ A =>
      hs.extClass.comp (Ext.mk₀ f) (add_zero 1)) (by
        intro a b
        rw [Ext.mk₀_add, Ext.comp_add]))
    (OMA.P_mo_337282.delta_bij _ hA i hz hs), ?_⟩
  intro f
  refine ⟨rfl, OMA.P_mo_337282.ext_shortExact _ i hz hs f, ?_⟩
  exact OMA.P_mo_337282.ext_class _ i hz hs f _
