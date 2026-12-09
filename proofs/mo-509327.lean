import OMAStatements.S_mo_509327

open OMA.S_mo_509327 in
theorem OMA.solution : type_of% @OMA.S_mo_509327.main := by
  intro α hα
  have hcard : α.card ≤ Cardinal.aleph 1 := by
    have h := Cardinal.lt_ord.mp hα
    have h2 : Cardinal.aleph.{0} 2 = Order.succ (Cardinal.aleph 1) := by
      rw [← Cardinal.aleph_succ]; norm_num
    exact Order.lt_succ_iff.mp (h2 ▸ h)
  let W := (Cardinal.aleph.{0} 1).ord.ToType
  obtain ⟨g⟩ : Nonempty (α.ToType ↪ W) := by
    rwa [← Cardinal.le_def, Cardinal.mk_toType, Cardinal.mk_ord_toType]
  obtain ⟨e⟩ : Nonempty (W ↪ ℝ) := by
    rw [← Cardinal.le_def, Cardinal.mk_ord_toType, Cardinal.mk_real]
    exact Cardinal.aleph_one_le_continuum
  let φ (w : W) : {t : α.ToType | g t ≤ w} ↪o ℝ := by
    have hI : (Set.Iic w).Countable := by
      rw [← Set.Iio_insert]
      refine Set.Countable.insert _ ?_
      rw [Cardinal.countable_iff_lt_aleph_one]
      exact Cardinal.mk_Iio_toType_ord_lt w
    have hc : ({t : α.ToType | g t ≤ w} : Set α.ToType).Countable := hI.preimage g.injective
    have := hc.to_subtype
    exact Classical.choice (Order.embedding_from_countable_to_dense _ _)
  let ψ (w : W) (t : α.ToType) : ℝ := if h : g t ≤ w then φ w ⟨t, h⟩ else 0
  let C (t : α.ToType) := (fun w => (e w, ψ w t)) '' Set.Ici (g t)
  have hproj (t) : Prod.fst '' C t = e '' Set.Ici (g t) := by simp only [C, Set.image_image]
  have hmem (t w) (h : g t ≤ w) : (e w, ψ w t) ∈ C t := ⟨w, h, rfl⟩
  have hcoord {w v : W} {t s : α.ToType} {x y z : ℝ}
      (h : (e w, ψ w t) = (x, y)) (h' : (e v, ψ v s) = (x, z)) :
      w = v := e.injective ((congrArg Prod.fst h).trans (congrArg Prod.fst h').symm)
  have hlt (t s : α.ToType) : CurveLt (C t) (C s) ↔ t < s := by
    let w := max (g t) (g s)
    have ht : g t ≤ w := le_max_left _ _
    have hs : g s ≤ w := le_max_right _ _
    refine ⟨fun h => ?_, fun h => ⟨⟨e w, ⟨_, hmem t w ht, rfl⟩,
      ⟨_, hmem s w hs, rfl⟩⟩, ?_⟩⟩
    · have H := h.2 _ _ _ (hmem t w ht) (hmem s w hs)
      simpa [ψ, ht, hs] using H
    · rintro x y z ⟨v, hv, he⟩ ⟨v', hv', he'⟩
      obtain rfl := hcoord he he'
      have hy : ψ v t = y := congrArg Prod.snd he
      have hz : ψ v s = z := congrArg Prod.snd he'
      rw [← hy, ← hz]
      change g t ≤ v at hv
      change g s ≤ v at hv'
      simp only [ψ, dif_pos hv, dif_pos hv']
      exact (φ v).strictMono (show (⟨t, hv⟩ : {i : α.ToType | g i ≤ v}) < ⟨s, hv'⟩ from h)
  have hinj : Function.Injective C := by
    intro t s h
    have e₁ := hlt t s
    have e₂ := hlt s t
    rw [h] at e₁ e₂
    have hn : ¬ CurveLt (C s) (C s) := fun H => lt_irrefl s ((hlt s s).mp H)
    exact le_antisymm (le_of_not_gt (hn ∘ e₂.mpr)) (le_of_not_gt (hn ∘ e₁.mpr))
  refine ⟨Set.range C, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩ x y z ⟨w, hw, h⟩ ⟨v, hv, h'⟩
    obtain rfl := hcoord h h'
    exact (congrArg Prod.snd h).symm.trans (congrArg Prod.snd h')
  · rintro _ ⟨t, rfl⟩ _ ⟨s, rfl⟩
    rw [hproj, hproj]
    rcases le_total (g t) (g s) with h | h
    · exact Or.inr (Set.image_mono (Set.Ici_subset_Ici.mpr h))
    · exact Or.inl (Set.image_mono (Set.Ici_subset_Ici.mpr h))
  · rintro _ ⟨t, rfl⟩ _ ⟨s, rfl⟩ h
    simpa only [hlt] using (lt_or_gt_of_ne (ne_of_apply_ne C h))
  · let emb : ((· < ·) : α.ToType → α.ToType → Prop) ↪r
        (fun A B : Set.range C => CurveLt A.1 B.1) :=
      ⟨⟨fun t => ⟨C t, t, rfl⟩, fun _ _ h => hinj (congrArg Subtype.val h)⟩, hlt _ _⟩
    let iso := RelIso.ofSurjective emb (by rintro ⟨_, t, rfl⟩; exact ⟨t, rfl⟩)
    have hwo : IsWellOrder (Set.range C) (fun A B : Set.range C => CurveLt A.1 B.1) :=
      RelEmbedding.isWellOrder iso.symm.toRelEmbedding
    exact ⟨hwo, (RelIso.ordinalType_congr iso).symm.trans (Ordinal.type_toType α)⟩
