import OMAStatements.S_mo_463094

open OMA.S_mo_463094

namespace OMA.P463094

theorem enum_exists (α : Ordinal.{0}) (h : α < Ordinal.omega 2) :
    ∃ E : Ordinal.{0} → Ordinal.{0}, ∀ β, β < α → ∃ ξ, ξ < Ordinal.omega 1 ∧ E ξ = β := by
  classical
  have h1 : α.card < Cardinal.aleph 2 := by
    rw [← Cardinal.ord_aleph 2] at h
    exact Cardinal.lt_ord.mp h
  have h2 : α.card ≤ Cardinal.aleph 1 := by
    have : Cardinal.aleph 2 = Order.succ (Cardinal.aleph 1) := by
      rw [Cardinal.succ_aleph]
      norm_num
    rw [this] at h1
    exact Order.lt_succ_iff.mp h1
  have h3 : (Ordinal.omega 1).card = Cardinal.aleph 1 := by
    rw [← Cardinal.ord_aleph 1, Cardinal.card_ord]
  have h4 : Cardinal.mk (Set.Iio α) ≤ Cardinal.mk (Set.Iio (Ordinal.omega 1)) := by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, h3]
    exact Cardinal.lift_le.mpr h2
  obtain ⟨f⟩ := Cardinal.le_def _ _ |>.mp h4
  refine ⟨fun ξ => if h : ∃ b : Set.Iio α, ((f b : Set.Iio (Ordinal.omega 1)) : Ordinal) = ξ
    then ((Classical.choose h : Set.Iio α) : Ordinal) else 0, ?_⟩
  intro β hβ
  have hβ' : β ∈ Set.Iio α := Set.mem_Iio.mpr hβ
  refine ⟨((f ⟨β, hβ'⟩ : Set.Iio (Ordinal.omega 1)) : Ordinal), (f ⟨β, hβ'⟩).2, ?_⟩
  have hex : ∃ b : Set.Iio α, ((f b : Set.Iio (Ordinal.omega 1)) : Ordinal) =
      ((f ⟨β, hβ'⟩ : Set.Iio (Ordinal.omega 1)) : Ordinal) := ⟨⟨β, hβ'⟩, rfl⟩
  dsimp only
  rw [dif_pos hex]
  have h5 := f.injective (Subtype.ext (Classical.choose_spec hex))
  rw [h5]

theorem countable_Iic (ξ : Ordinal.{0}) (h : ξ < Ordinal.omega 1) :
    (Set.Iic ξ).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable]
  have : Set.Iic ξ ⊆ Set.Iio (Order.succ ξ) := fun x hx => Set.mem_Iio.mpr (Order.lt_succ_iff.mpr hx)
  refine le_trans (Cardinal.mk_le_mk_of_subset this) ?_
  rw [Cardinal.mk_Iio_ordinal]
  have h2 : Order.succ ξ < Ordinal.omega 1 := (Cardinal.isSuccLimit_omega 1).succ_lt h
  have h1 : (Order.succ ξ).card < Cardinal.aleph 1 := by
    rw [← Cardinal.ord_aleph 1] at h2
    exact Cardinal.lt_ord.mp h2
  have h3 : (Order.succ ξ).card ≤ Cardinal.aleph0 := Cardinal.lt_aleph_one_iff.mp h1
  simpa using Cardinal.lift_le.mpr h3

theorem countable_Iio (γ : Ordinal.{0}) (h : γ < Ordinal.omega 1) :
    (Set.Iio γ).Countable := by
  have h1 : Order.succ γ < Ordinal.omega 1 := (Cardinal.isSuccLimit_omega 1).succ_lt h
  have : Set.Iio γ ⊆ Set.Iic γ := fun x hx => Set.mem_Iic.mpr (le_of_lt hx)
  exact (countable_Iic γ h).mono this

theorem ub (α : Ordinal.{0}) (hα : α < Ordinal.omega 2) (F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    (hF : ∀ β, β < α → ∀ γ, γ < Ordinal.omega 1 → F β γ < Ordinal.omega 1) :
    ∃ u : Ordinal.{0} → Ordinal.{0}, (∀ γ, γ < Ordinal.omega 1 → u γ < Ordinal.omega 1) ∧
      ∀ β, β < α → {γ : Ordinal.{0} | γ < Ordinal.omega 1 ∧ ¬ F β γ < u γ}.Countable := by
  classical
  obtain ⟨E, hE⟩ := enum_exists α hα
  refine ⟨fun γ => ⨆ ξ : Set.Iio γ,
    ((if F (E ξ) γ < Ordinal.omega 1 then F (E ξ) γ else 0) + 1), ?_, ?_⟩
  · intro γ hγ
    have : Countable (Set.Iio γ) := (countable_Iio γ hγ).to_subtype
    refine Ordinal.iSup_lt_omega_one (fun i => ?_)
    refine (Cardinal.isSuccLimit_omega 1).add_one_lt ?_
    by_cases h : F (E i) γ < Ordinal.omega 1
    · simp [h]
    · simpa [h] using Ordinal.omega_pos 1
  · intro β hβ
    obtain ⟨ξ, hξ, hEξ⟩ := hE β hβ
    refine (countable_Iic ξ hξ).mono ?_
    rintro γ ⟨hγ, hnot⟩
    by_contra hle
    have hlt : ξ < γ := not_le.mp hle
    apply hnot
    have h1 := Ordinal.lt_iSup_add_one
      (fun i : Set.Iio γ => (if F (E i) γ < Ordinal.omega 1 then F (E i) γ else 0)) ⟨ξ, hlt⟩
    have h2 : F β γ < Ordinal.omega 1 := hF β hβ γ hγ
    simpa [hEξ, h2] using h1

noncomputable def step (α : Ordinal.{0}) (rec : ∀ β, β < α → Ordinal.{0} → Ordinal.{0}) :
    Ordinal.{0} → Ordinal.{0} := by
  classical
  exact if h : α < Ordinal.omega 2 ∧ ∀ β, β < α → ∀ γ, γ < Ordinal.omega 1 →
      (fun β => if hβ : β < α then rec β hβ else fun _ => (0 : Ordinal.{0})) β γ < Ordinal.omega 1
    then Classical.choose (ub α h.1 (fun β => if hβ : β < α then rec β hβ else fun _ => 0) h.2)
    else fun _ => 0

noncomputable def G : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} :=
  WellFoundedLT.fix (motive := fun _ => Ordinal.{0} → Ordinal.{0}) step

theorem G_eq (α : Ordinal.{0}) : G α = step α (fun β _ => G β) :=
  WellFoundedLT.fix_eq (motive := fun _ => Ordinal.{0} → Ordinal.{0}) step α

theorem G_good (α : Ordinal.{0}) : α < Ordinal.omega 2 →
    (∀ γ, γ < Ordinal.omega 1 → G α γ < Ordinal.omega 1) ∧
    ∀ β, β < α → {γ : Ordinal.{0} | γ < Ordinal.omega 1 ∧ ¬ G β γ < G α γ}.Countable := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro hα
    have hIH : ∀ β, β < α → ∀ γ, γ < Ordinal.omega 1 → G β γ < Ordinal.omega 1 :=
      fun β hβ => (ih β hβ (lt_trans hβ hα)).1
    have hF : ∀ β, β < α → ∀ γ, γ < Ordinal.omega 1 →
        (fun β => if hβ : β < α then (fun β _ => G β) β hβ else fun _ => (0 : Ordinal.{0})) β γ
          < Ordinal.omega 1 := by
      intro β hβ γ hγ
      simp only [dif_pos hβ]
      exact hIH β hβ γ hγ
    have hcond : α < Ordinal.omega 2 ∧ ∀ β, β < α → ∀ γ, γ < Ordinal.omega 1 →
        (fun β => if hβ : β < α then (fun β _ => G β) β hβ else fun _ => (0 : Ordinal.{0})) β γ
          < Ordinal.omega 1 := ⟨hα, hF⟩
    have hG : G α = Classical.choose (ub α hα
        (fun β => if hβ : β < α then (fun β _ => G β) β hβ else fun _ => 0) hF) := by
      rw [G_eq α]
      unfold step
      rw [dif_pos hcond]
    have hspec := Classical.choose_spec (ub α hα
        (fun β => if hβ : β < α then (fun β _ => G β) β hβ else fun _ => 0) hF)
    rw [← hG] at hspec
    refine ⟨hspec.1, fun β hβ => ?_⟩
    have := hspec.2 β hβ
    simpa [dif_pos hβ] using this

end OMA.P463094

theorem OMA.solution : type_of% @OMA.S_mo_463094.main := by
  refine ⟨OMA.P463094.G, fun α hα => (OMA.P463094.G_good α hα).1, fun β α hβα hα => ?_⟩
  exact (OMA.P463094.G_good α hα).2 β hβα
