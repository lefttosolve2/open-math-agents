import OMAStatements.S_arxiv_2309_01893

open Set

private lemma intervalImage {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g (Icc a b))
    (hm : StrictMonoOn g (Icc a b) ∨ StrictAntiOn g (Icc a b)) :
    g '' Icc a b = uIcc (g a) (g b) := by
  rw [← uIcc_of_le hab] at hc hm ⊢
  exact hm.elim (fun h => hc.image_uIcc_of_monotoneOn h.monotoneOn)
    (fun h => hc.image_uIcc_of_antitoneOn h.antitoneOn)

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01893.main := by
  intro f g₁ g₂ x₁ x₂ y₁ y₂ hx hy hf hc₁ hc₂ hm₁ hm₂ he₁ he₂ hs
  have hi₁ : InjOn g₁ (Icc y₁ y₂) :=
    hm₁.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hi₂ : InjOn g₂ (Icc x₁ x₂) :=
    hm₂.elim StrictMonoOn.injOn StrictAntiOn.injOn
  let e := (hc₁.domRestrict.isClosedEmbedding hi₁.injective).isEmbedding.toHomeomorph
  have hImage : g₂ '' Icc x₁ x₂ = g₁ '' Icc y₁ y₂ := by
    rw [intervalImage hx hc₂ hm₂, intervalImage hy hc₁ hm₁, he₁, he₂]
  let r : Icc x₁ x₂ → range ((Icc y₁ y₂).domRestrict g₁) :=
    fun x => ⟨g₂ x, by
      have hxImage : g₂ x ∈ g₁ '' Icc y₁ y₂ := hImage ▸ mem_image_of_mem g₂ x.property
      obtain ⟨y, hy, heq⟩ := hxImage
      exact ⟨⟨y, hy⟩, heq⟩⟩
  let G : Icc x₁ x₂ → Icc y₁ y₂ := e.symm ∘ r
  have hG : Continuous G := e.symm.continuous.comp (hc₂.domRestrict.subtype_mk _)
  have hMatch (x : Icc x₁ x₂) : g₁ (G x) = g₂ x := by
    have hh := congrArg Subtype.val (e.apply_symm_apply (r x))
    change g₁ (G x) = g₂ x at hh
    exact hh
  let a : Icc x₁ x₂ := ⟨x₁, left_mem_Icc.mpr hx⟩
  let b : Icc x₁ x₂ := ⟨x₂, right_mem_Icc.mpr hx⟩
  have ha : (G a : ℝ) = y₁ :=
    hi₁ (G a).property (left_mem_Icc.mpr hy) ((hMatch a).trans he₁.symm)
  have hb : (G b : ℝ) = y₂ :=
    hi₁ (G b).property (right_mem_Icc.mpr hy) ((hMatch b).trans he₂.symm)
  let F : Icc x₁ x₂ → ℝ := fun x => f (x, G x)
  have hF : Continuous F :=
    hf.comp (continuous_subtype_val.prodMk (continuous_subtype_val.comp hG))
  have hPre : IsPreconnected (range F) := by
    rw [← image_univ]
    exact (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc).isPreconnected_univ.image
      F hF.continuousOn
  have hFa : F a = f (x₁, y₁) := by simp [F, a, ha]
  have hFb : F b = f (x₂, y₂) := by simp [F, b, hb]
  have hz : 0 ∈ range F := by
    have hsign : F a * F b < 0 := by rwa [hFa, hFb]
    rcases mul_neg_iff.mp hsign with h | h
    · exact hPre.ordConnected.out (mem_range_self b) (mem_range_self a) ⟨h.2.le, h.1.le⟩
    · exact hPre.ordConnected.out (mem_range_self a) (mem_range_self b) ⟨h.1.le, h.2.le⟩
  obtain ⟨x, hzero⟩ := hz
  have hxa : x ≠ a := by
    intro h
    rw [h, hFa] at hzero
    simp [hzero] at hs
  have hxb : x ≠ b := by
    intro h
    rw [h, hFb] at hzero
    simp [hzero] at hs
  have hy₁ : (G x : ℝ) ≠ y₁ := by
    intro h
    apply hxa
    apply Subtype.ext
    exact hi₂ x.property a.property ((hMatch x).symm.trans (by rw [h, he₁]))
  have hy₂ : (G x : ℝ) ≠ y₂ := by
    intro h
    apply hxb
    apply Subtype.ext
    exact hi₂ x.property b.property ((hMatch x).symm.trans (by rw [h, he₂]))
  exact ⟨x, ⟨lt_of_le_of_ne x.property.1 (Ne.symm (fun h => hxa (Subtype.ext h))),
      lt_of_le_of_ne x.property.2 (fun h => hxb (Subtype.ext h))⟩,
    G x, ⟨lt_of_le_of_ne (G x).property.1 hy₁.symm,
      lt_of_le_of_ne (G x).property.2 hy₂⟩, hzero, sub_eq_zero.mpr (hMatch x).symm⟩
