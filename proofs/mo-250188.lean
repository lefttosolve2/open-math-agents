import OMAStatements.S_mo_250188

open SemidirectProduct
open OMA.S_mo_250188

variable {A G : Type*} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G]

private lemma cocycle_one (φ : G →* MulAut A) (f : Cocycles φ) : f.val 1 = 1 := by
  have h : f.val 1 = f.val 1 * f.val 1 := by
    simpa using f.property.2 1 1
  have h' : (1 : A) = f.val 1 := by
    calc
      (1 : A) = (f.val 1)⁻¹ * f.val 1 := by simp
      _ = (f.val 1)⁻¹ * (f.val 1 * f.val 1) :=
        congrArg (fun x => (f.val 1)⁻¹ * x) h
      _ = f.val 1 := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  exact h'.symm

private def cocycleToSection (φ : G →* MulAut A) (f : Cocycles φ) : Sections φ :=
  ⟨{ toFun := fun g => (⟨f.val g, g⟩ : A ⋊[φ] G),
     map_one' := by
       ext
       · simp [cocycle_one φ f]
       · rfl,
     map_mul' := by
       intro g h
       ext
       · simp [f.property.2 g h]
       · rfl },
   by
     constructor
     · intro g
       rfl
     · simpa using f.property.1⟩

private def sectionToCocycle (φ : G →* MulAut A) (s : Sections φ) : Cocycles φ :=
  ⟨fun g => (s.val g).left, s.property.2, by
    intro g h
    have hm := congrArg (fun x : A ⋊[φ] G => x.left) (map_mul s.val g h)
    simpa [s.property.1 g] using hm⟩

private lemma inl_conj_left (φ : G →* MulAut A) (a : A) (x : A ⋊[φ] G) :
    (SemidirectProduct.inl a * x * (SemidirectProduct.inl a)⁻¹).left =
      a * x.left * φ x.right a⁻¹ := by
  simp

private lemma cocycleToSection_related {φ : G →* MulAut A} {f h : Cocycles φ}
    (hr : CocycleRelated φ f h) :
    SectionRelated φ (cocycleToSection φ f) (cocycleToSection φ h) := by
  rcases hr with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  intro g
  ext
  · rw [inl_conj_left]
    simpa [cocycleToSection] using ha g
  · simp [cocycleToSection]

private lemma sectionToCocycle_related {φ : G →* MulAut A} {s t : Sections φ}
    (hr : SectionRelated φ s t) :
    CocycleRelated φ (sectionToCocycle φ s) (sectionToCocycle φ t) := by
  rcases hr with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  intro g
  have hleft := congrArg (fun x : A ⋊[φ] G => x.left) (ha g)
  rw [inl_conj_left] at hleft
  simpa [sectionToCocycle, s.property.1 g] using hleft

private lemma sectionToCocycle_cocycleToSection (φ : G →* MulAut A) (f : Cocycles φ) :
    sectionToCocycle φ (cocycleToSection φ f) = f := by
  apply Subtype.ext
  funext g
  rfl

private lemma cocycleToSection_sectionToCocycle (φ : G →* MulAut A) (s : Sections φ) :
    cocycleToSection φ (sectionToCocycle φ s) = s := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro g
  ext
  · rfl
  · exact (s.property.1 g).symm

private def cocycleQuotToSectionQuot (φ : G →* MulAut A) :
    Quot (CocycleRelated φ) → Quot (SectionRelated φ) :=
  Quot.lift (fun f => Quot.mk _ (cocycleToSection φ f)) (by
    intro f h hr
    exact Quot.sound (cocycleToSection_related (φ := φ) (f := f) (h := h) hr))

private def sectionQuotToCocycleQuot (φ : G →* MulAut A) :
    Quot (SectionRelated φ) → Quot (CocycleRelated φ) :=
  Quot.lift (fun s => Quot.mk _ (sectionToCocycle φ s)) (by
    intro s t hr
    exact Quot.sound (sectionToCocycle_related (φ := φ) (s := s) (t := t) hr))

private lemma sectionQuot_cocycleQuot_aux (φ : G →* MulAut A) (f : Cocycles φ) :
    sectionQuotToCocycleQuot φ (cocycleQuotToSectionQuot φ (Quot.mk _ f)) = Quot.mk _ f := by
  change Quot.mk _ (sectionToCocycle φ (cocycleToSection φ f)) = Quot.mk _ f
  rw [sectionToCocycle_cocycleToSection]

private lemma cocycleQuot_sectionQuot_aux (φ : G →* MulAut A) (s : Sections φ) :
    cocycleQuotToSectionQuot φ (sectionQuotToCocycleQuot φ (Quot.mk _ s)) = Quot.mk _ s := by
  change Quot.mk _ (cocycleToSection φ (sectionToCocycle φ s)) = Quot.mk _ s
  rw [cocycleToSection_sectionToCocycle]

private lemma sectionQuot_cocycleQuot (φ : G →* MulAut A) (q : Quot (CocycleRelated φ)) :
    sectionQuotToCocycleQuot φ (cocycleQuotToSectionQuot φ q) = q :=
  Quot.ind (β := fun x => sectionQuotToCocycleQuot φ (cocycleQuotToSectionQuot φ x) = x)
    (fun f => sectionQuot_cocycleQuot_aux φ f) q

private lemma cocycleQuot_sectionQuot (φ : G →* MulAut A) (q : Quot (SectionRelated φ)) :
    cocycleQuotToSectionQuot φ (sectionQuotToCocycleQuot φ q) = q :=
  Quot.ind (β := fun x => cocycleQuotToSectionQuot φ (sectionQuotToCocycleQuot φ x) = x)
    (fun s => cocycleQuot_sectionQuot_aux φ s) q

private def quotientEquiv (φ : G →* MulAut A) :
    Quot (CocycleRelated φ) ≃ Quot (SectionRelated φ) :=
  { toFun := cocycleQuotToSectionQuot φ,
    invFun := sectionQuotToCocycleQuot φ,
    left_inv := sectionQuot_cocycleQuot φ,
    right_inv := cocycleQuot_sectionQuot φ }

private lemma cocycleToSection_trivial (φ : G →* MulAut A) :
    cocycleToSection φ (trivialCocycle φ) = standardSection φ := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro g
  ext
  · simp [cocycleToSection, trivialCocycle, standardSection]
  · rfl

private lemma cocycleToSection_eq_of_left_eq (φ : G →* MulAut A)
    (f : Cocycles φ) (s : Sections φ)
    (h : ∀ g, (s.val g).left = f.val g) :
    cocycleToSection φ f = s := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro g
  ext
  · exact (h g).symm
  · exact (s.property.1 g).symm

theorem OMA.solution : type_of% @OMA.S_mo_250188.main := by
  intro A G _ _ _ _ φ
  refine ⟨quotientEquiv φ, ?_, ?_⟩
  · change cocycleQuotToSectionQuot φ (Quot.mk (CocycleRelated φ) (trivialCocycle φ)) =
      Quot.mk (SectionRelated φ) (standardSection φ)
    change Quot.mk (SectionRelated φ) (cocycleToSection φ (trivialCocycle φ)) =
      Quot.mk (SectionRelated φ) (standardSection φ)
    rw [cocycleToSection_trivial]
  · intro f s h
    change cocycleQuotToSectionQuot φ (Quot.mk (CocycleRelated φ) f) =
      Quot.mk (SectionRelated φ) s
    change Quot.mk (SectionRelated φ) (cocycleToSection φ f) =
      Quot.mk (SectionRelated φ) s
    rw [cocycleToSection_eq_of_left_eq φ f s h]
