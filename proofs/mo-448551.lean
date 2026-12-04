import OMAStatements.S_mo_448551
import Mathlib

private def place (e : ℚ ≃o Set.Iio (0 : ℚ)) : WithTop (WithBot ℚ) → WithBot ℚ :=
  WithTop.recTopCoe (0 : ℚ) (WithBot.recBotCoe ⊥ (fun q => ((e q).val : WithBot ℚ)))

private lemma place_strict (e : ℚ ≃o Set.Iio (0 : ℚ)) : StrictMono (place e) := by
  intro a b h
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;> simp_all [place]
  case coe.top a =>
    cases a using WithBot.recBotCoe <;> simp [place]
    exact (e _).property
  case coe.coe a b =>
    cases a using WithBot.recBotCoe <;> cases b using WithBot.recBotCoe <;> simp_all [place]

private lemma place_range (e : ℚ ≃o Set.Iio (0 : ℚ)) : Set.range (place e) = Set.Iic ((0 : ℚ) : WithBot ℚ) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact (place_strict e).monotone (show a ≤ ⊤ from le_top)
  · intro h
    cases x using WithBot.recBotCoe with
    | bot => exact ⟨((⊥ : WithBot ℚ) : WithTop (WithBot ℚ)), rfl⟩
    | coe q =>
      have hq : q ≤ 0 := WithBot.coe_le_coe.mp h
      rcases hq.lt_or_eq with hn | rfl
      · let t : Set.Iio (0 : ℚ) := ⟨q, hn⟩
        refine ⟨(((e.symm t : ℚ) : WithBot ℚ) : WithTop (WithBot ℚ)), ?_⟩
        change (((e (e.symm t)).val : ℚ) : WithBot ℚ) = _
        rw [e.apply_symm_apply]
      · exact ⟨⊤, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_448551.main := by
  letI : Countable ((ℚ ⊕ₗ Unit) ⊕ₗ ℚ) := by
    change Countable ((ℚ ⊕ Unit) ⊕ ℚ)
    infer_instance
  refine ⟨Order.iso_of_countable_dense _ _, ?_⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense ℚ (Set.Iio (0 : ℚ))
  let g : WithTop (WithBot ℚ) ↪o WithBot ℚ :=
    { toFun := place e
      inj' := (place_strict e).injective
      map_rel_iff' := (place_strict e).le_iff_le }
  refine ⟨g, ?_⟩
  change IsLowerSet (Set.range (place e))
  rw [place_range]
  exact isLowerSet_Iic _
