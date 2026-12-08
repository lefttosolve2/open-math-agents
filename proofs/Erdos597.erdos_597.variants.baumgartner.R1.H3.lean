import OMAReductions.R_Erdos597_erdos_597_variants_baumgartner_R1

/-! Transfinite construction proof for Erdos597.erdos_597.variants.baumgartner.R1.H3. -/

open Set Function Ordinal Cardinal
open scoped Ordinal Cardinal

theorem OMA.solution : OMA.R_Erdos597_erdos_597_variants_baumgartner_R1.H3 := by
  dsimp only [OMA.R_Erdos597_erdos_597_variants_baumgartner_R1.H3]
  intro r S hS
  let W := (ω_ 1 : Ordinal.{0}).ToType
  have hW_mk : #W = ℵ₁ := by
    rw [Cardinal.mk_toType, Ordinal.card_omega]
  have hW_ord : (#W).ord = typeLT W := by
    rw [hW_mk, Cardinal.ord_aleph, Ordinal.type_toType]
  have hW_inf : ℵ₀ ≤ #W := by
    rw [hW_mk]
    exact Cardinal.aleph0_le_aleph 1
  have hIic_cnt : ∀ a : W, (Set.Iic a).Countable := by
    intro a
    rw [← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.lt_aleph_one_iff, ← hW_mk]
    exact Cardinal.mk_Iic_lt a hW_ord hW_inf
  have hIio_cnt : ∀ a : W, (Set.Iio a).Countable :=
    fun a => (hIic_cnt a).mono Set.Iio_subset_Iic_self
  have hprod_mk : #(ℕ × W) = #W := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat, hW_mk,
      Cardinal.aleph0_mul_aleph 1]
  obtain ⟨e⟩ := Cardinal.eq.mp hprod_mk
  let B : Set W := ⋃ j : ℕ, Set.Iic (r j)
  have hB_cnt : B.Countable := Set.countable_iUnion fun j => hIic_cnt (r j)
  have hstep_ne : ∀ (α : W) (rec : ∀ β : W, β < α → W),
      (S (e.symm α).1 \ (B ∪ Set.range (fun β : Set.Iio α =>
        rec β.1 (Set.mem_Iio.mp β.2)))).Nonempty := by
    intro α rec
    have : Countable (Set.Iio α) := (hIio_cnt α).to_subtype
    have hrec_cnt : (Set.range (fun β : Set.Iio α =>
        rec β.1 (Set.mem_Iio.mp β.2))).Countable :=
      Set.countable_range _
    have hU_cnt : (B ∪ Set.range (fun β : Set.Iio α =>
        rec β.1 (Set.mem_Iio.mp β.2))).Countable :=
      hB_cnt.union hrec_cnt
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hS (e.symm α).1 (hU_cnt.mono hempty)
  let f : W → W := (wellFounded_lt (α := W)).fix fun α rec =>
    Classical.choose (hstep_ne α rec)
  have hf_spec : ∀ α : W, f α ∈ S (e.symm α).1 ∧ f α ∉ B ∧
      ∀ β : W, β < α → f α ≠ f β := by
    intro α
    have hfix : f α = Classical.choose (hstep_ne α fun β _ => f β) :=
      WellFounded.fix_eq (wellFounded_lt (α := W)) _ α
    have hmem : f α ∈ S (e.symm α).1 \ (B ∪ Set.range (fun β : Set.Iio α => f β.1)) := by
      rw [hfix]
      exact Classical.choose_spec (hstep_ne α fun β _ => f β)
    refine ⟨hmem.1, ?_, ?_⟩
    · intro hB
      exact hmem.2 (Or.inl hB)
    · intro β hβα heq
      apply hmem.2
      exact Or.inr ⟨⟨β, hβα⟩, heq.symm⟩
  have hf_inj : Injective f := by
    intro α β heq
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact absurd heq.symm ((hf_spec β).2.2 α hlt)
    · rfl
    · exact absurd heq ((hf_spec α).2.2 β hgt)
  refine ⟨⟨fun p => f (e p), hf_inj.comp e.injective⟩, ?_, ?_⟩
  · intro i x
    have hm := (hf_spec (e (i, x))).1
    simpa using hm
  · intro i j x
    have hnotB := (hf_spec (e (j, x))).2.1
    change r i < f (e (j, x))
    by_contra hle
    rw [not_lt] at hle
    exact hnotB (Set.mem_iUnion.mpr ⟨i, hle⟩)
