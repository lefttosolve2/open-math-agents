import OMAStatements.S_arxiv_2309_01893

open Set
open scoped Interval

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01893.main := by
  intro f g₁ g₂ x₁ x₂ y₁ y₂ hx hy hf hg₁ hg₂ hm₁ hm₂ he₁ he₂ hneg
  let X := Icc x₁ x₂
  let Y := Icc y₁ y₂
  have hImg (g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
      (hm : StrictMonoOn g (Icc a b) ∨ StrictAntiOn g (Icc a b)) :
      g '' Icc a b = [[g a,g b]] := by
    rw [← uIcc_of_le hab] at hc hm ⊢
    rcases hm with h | h
    · exact hc.image_uIcc_of_monotoneOn h.monotoneOn
    · exact hc.image_uIcc_of_antitoneOn h.antitoneOn
  have hImgEq : g₁ '' Y = g₂ '' X := by
    change g₁ '' Icc y₁ y₂ = g₂ '' Icc x₁ x₂
    rw [hImg g₁ y₁ y₂ hy hg₁ hm₁, hImg g₂ x₁ x₂ hx hg₂ hm₂, he₁, he₂]
  have hi₁ : Y.InjOn g₁ := hm₁.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hi₂ : X.InjOn g₂ := hm₂.elim StrictMonoOn.injOn StrictAntiOn.injOn
  let a (y : Y) := g₁ y.val
  have ha : Continuous a := continuousOn_iff_continuous_restrict.mp hg₁
  have hai : Function.Injective a := by
    intro y z h
    exact Subtype.ext (hi₁ y.property z.property h)
  haveI : CompactSpace Y := isCompact_iff_compactSpace.mp isCompact_Icc
  have hb : Topology.IsEmbedding a := (ha.isClosedEmbedding hai).isEmbedding
  let h := hb.toHomeomorph
  let b (x : X) : Set.range a := ⟨g₂ x.val, by
    have hg : g₂ x.val ∈ g₁ '' Y := hImgEq.symm ▸ mem_image_of_mem g₂ x.property
    obtain ⟨y,hy,he⟩ := hg
    exact ⟨⟨y,hy⟩,he⟩⟩
  have hbc : Continuous b := by
    exact (continuousOn_iff_continuous_restrict.mp hg₂).subtype_mk _
  let γ (x : X) : Y := h.symm (b x)
  have hγ : Continuous γ := h.symm.continuous.comp hbc
  have hmatch (x : X) : g₁ (γ x).val = g₂ x.val :=
    congrArg Subtype.val (h.apply_symm_apply (b x))
  let F (x : X) := f (x.val, (γ x).val)
  have hF : Continuous F := hf.comp (continuous_subtype_val.prodMk
    (continuous_subtype_val.comp hγ))
  let xL : X := ⟨x₁, ⟨le_rfl,hx⟩⟩
  let xR : X := ⟨x₂, ⟨hx,le_rfl⟩⟩
  have hL : F xL = f (x₁,y₁) := by
    have he : (γ xL).val = y₁ := hi₁ (γ xL).property ⟨le_rfl,hy⟩ ((hmatch xL).trans he₁.symm)
    change f (x₁, (γ xL).val) = _
    rw [he]
  have hR : F xR = f (x₂,y₂) := by
    have he : (γ xR).val = y₂ := hi₁ (γ xR).property ⟨hy,le_rfl⟩ ((hmatch xR).trans he₂.symm)
    change f (x₂, (γ xR).val) = _
    rw [he]
  have hprod : F xL * F xR < 0 := by rw [hL,hR]; exact hneg
  haveI : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hzero : ∃ x : X, F x = 0 := by
    have hm : (0 : ℝ) ∈ Set.range F := by
      rcases mul_neg_iff.mp hprod with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · first | exact intermediate_value_univ xL xR hF ⟨hl.le,hr.le⟩
              | exact intermediate_value_univ xR xL hF ⟨hr.le,hl.le⟩
      · first | exact intermediate_value_univ xL xR hF ⟨hl.le,hr.le⟩
              | exact intermediate_value_univ xR xL hF ⟨hr.le,hl.le⟩
    exact hm
  obtain ⟨x,hx0⟩ := hzero
  have hxL : x.val ≠ x₁ := by
    intro e
    have ex : x = xL := Subtype.ext e
    rw [← ex, hx0, zero_mul] at hprod
    exact (lt_irrefl _ hprod)
  have hxR : x.val ≠ x₂ := by
    intro e
    have ex : x = xR := Subtype.ext e
    rw [← ex, hx0, mul_zero] at hprod
    exact (lt_irrefl _ hprod)
  have hyL : (γ x).val ≠ y₁ := by
    intro e
    apply hxL
    apply hi₂ x.property xL.property
    have hm := hmatch x
    rw [e, he₁] at hm
    exact hm.symm
  have hyR : (γ x).val ≠ y₂ := by
    intro e
    apply hxR
    apply hi₂ x.property xR.property
    have hm := hmatch x
    rw [e, he₂] at hm
    exact hm.symm
  exact ⟨x.val, ⟨lt_of_le_of_ne x.property.1 (Ne.symm hxL), lt_of_le_of_ne x.property.2 hxR⟩,
    (γ x).val, ⟨lt_of_le_of_ne (γ x).property.1 (Ne.symm hyL),
      lt_of_le_of_ne (γ x).property.2 hyR⟩, hx0, sub_eq_zero.mpr (hmatch x).symm⟩
